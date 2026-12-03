import React, { useEffect, useImperativeHandle, useRef, useState } from 'react';
import * as THREE from 'three';
import { OrbitControls } from 'three/examples/jsm/controls/OrbitControls.js';
import { RoomEnvironment } from 'three/examples/jsm/environments/RoomEnvironment.js';
import { Camera, Compass, Crosshair, Eye, Layers, Maximize2, Orbit } from 'lucide-react';
import { popcount4, torusShortestDelta } from '../lib/explorerEngine';
import { ATOMS, maskToSetString, maskToVgiString, mixColor } from '../lib/sixteen3';

export type Topology3DMode = 'torus' | 'relief' | 'strata';
export type CameraPreset = 'iso' | 'top' | 'side' | 'close';

export interface Beam3D {
  x0: number;
  y0: number;
  x1: number;
  y1: number;
  mask: number;
  age: number;
}

export interface Ripple3D {
  x: number;
  y: number;
  colorMask: number;
  age: number;
  maxAge: number;
}

export interface Node3D {
  id: number;
  parent: number;
  x: number;
  y: number;
  mask: number;
}

export interface HoveredCellInfo {
  x: number;
  y: number;
  mask: number;
  isBody: boolean;
  isMembrane: boolean;
  nodeId: number | null;
}

export interface Organism3DHandle {
  captureFrame: () => string | null;
  setPreset: (preset: CameraPreset) => void;
}

export interface Organism3DCanvasProps {
  W: number;
  H: number;
  grid: Uint8Array;
  body?: Uint8Array;
  nodes?: Node3D[];
  activeTipPos?: [number, number] | null;
  beams?: Beam3D[];
  ripples?: Ripple3D[];
  dataVersion: number;
  topology: Topology3DMode;
  onTopologyChange: (mode: Topology3DMode) => void;
  onCellClick?: (x: number, y: number) => void;
  onCaptureFrame?: (dataUrl: string) => void;
  heightClass?: string;
  showEmptySea?: boolean;
  accentLabel?: string;
  clickHint?: string;
  describeCell?: (x: number, y: number, mask: number) => { label: string; detail?: string } | null;
}

// Module-scope scratch math objects (zero GC in render/sync loops)
const _vec3A = new THREE.Vector3();
const _vec3B = new THREE.Vector3();
const _vec3C = new THREE.Vector3();
const _normal = new THREE.Vector3();
const _tangentU = new THREE.Vector3();
const _tangentV = new THREE.Vector3();
const _up = new THREE.Vector3(0, 1, 0);
const _quat = new THREE.Quaternion();
const _mat4 = new THREE.Matrix4();
const _scale = new THREE.Vector3();
const _color = new THREE.Color();

const TORUS_R = 9.0;
const TORUS_r = 9.0; // Perfect Horn Torus (R === r)
const RELIEF_SPAN_X = 34;
const STRATA_Y = [-3.6, -1.2, 1.2, 3.6];
const MAX_BEAMS = 12;
const BEAM_SEGMENTS = 16;
const MAX_LINEAGE_EDGES = 220;
const MAX_RIPPLES = 16;
const MAX_GLOW_BRIDGES = 22000;

const ADJ_DIRS: [number, number, number][] = [
  [1, 0, 1.0],
  [0, 1, 1.0],
  [1, 1, 0.62],
  [-1, 1, 0.62],
];

const NB8: [number, number][] = [
  [-1, -1],
  [-1, 0],
  [-1, 1],
  [0, -1],
  [0, 1],
  [1, -1],
  [1, 0],
  [1, 1],
];

function hornThroatMaxElev(cosV: number): number {
  if (cosV >= -0.02) return 99;
  return Math.max(0.015, ((TORUS_R * (1 + cosV)) / -cosV) * 0.82);
}

function computeSurfaceTransform(
  x: number,
  y: number,
  W: number,
  H: number,
  topology: Topology3DMode,
  elevation: number,
  posOut: THREE.Vector3,
  normalOut: THREE.Vector3,
) {
  if (topology === 'torus') {
    const u = ((x + 0.5) / W) * Math.PI * 2;
    const v = ((y + 0.5) / H) * Math.PI * 2;
    const cosU = Math.cos(u);
    const sinU = Math.sin(u);
    const cosV = Math.cos(v);
    const sinV = Math.sin(v);

    const safeElev = Math.min(elevation, hornThroatMaxElev(cosV));
    normalOut.set(cosV * cosU, sinV, cosV * sinU).normalize();
    const rad = TORUS_R + (TORUS_r + safeElev) * cosV;
    posOut.set(rad * cosU, (TORUS_r + safeElev) * sinV, rad * sinU);
  } else {
    const spanZ = (RELIEF_SPAN_X * H) / Math.max(1, W);
    const px = ((x + 0.5) / W - 0.5) * RELIEF_SPAN_X;
    const pz = ((y + 0.5) / H - 0.5) * spanZ;
    posOut.set(px, elevation, pz);
    normalOut.set(0, 1, 0);
  }
}

export const Organism3DCanvas = React.forwardRef<Organism3DHandle, Organism3DCanvasProps>(
  (
    {
      W,
      H,
      grid,
      body,
      nodes = [],
      activeTipPos = null,
      beams = [],
      ripples = [],
      dataVersion,
      topology,
      onTopologyChange,
      onCellClick,
      onCaptureFrame,
      heightClass = 'h-[470px]',
      showEmptySea = false,
      accentLabel,
      clickHint = 'Drag: Orbit · Scroll: Zoom · Right-Drag: Pan · Click cell: Inject',
      describeCell,
    },
    ref,
  ) => {
    const mountRef = useRef<HTMLDivElement | null>(null);
    const [followTip, setFollowTip] = useState(false);
    const [hovered, setHovered] = useState<HoveredCellInfo | null>(null);
    const [dockCollapsed, setDockCollapsed] = useState(false);
    const [surfaceOpacity, setSurfaceOpacity] = useState(0.85);

    // Live mutable state read by the imperative Three.js loop without remounting
    const latestPropsRef = useRef({
      W,
      H,
      grid,
      body,
      nodes,
      activeTipPos,
      beams,
      ripples,
      dataVersion,
      topology,
      followTip,
      showEmptySea,
      surfaceOpacity,
      onCellClick,
    });
    latestPropsRef.current = {
      W,
      H,
      grid,
      body,
      nodes,
      activeTipPos,
      beams,
      ripples,
      dataVersion,
      topology,
      followTip,
      showEmptySea,
      surfaceOpacity,
      onCellClick,
    };

    const threeHandlesRef = useRef<{
      renderer: THREE.WebGLRenderer;
      scene: THREE.Scene;
      camera: THREE.PerspectiveCamera;
      controls: OrbitControls;
      applyPreset: (preset: CameraPreset, topo: Topology3DMode) => void;
      syncCells: () => void;
      syncOpacity: (opacity: number) => void;
    } | null>(null);

    useImperativeHandle(ref, () => ({
      captureFrame: () => {
        const h = threeHandlesRef.current;
        if (!h) return null;
        h.renderer.render(h.scene, h.camera);
        return h.renderer.domElement.toDataURL('image/png');
      },
      setPreset: (preset: CameraPreset) => {
        const h = threeHandlesRef.current;
        if (!h) return;
        h.applyPreset(preset, latestPropsRef.current.topology);
      },
    }));

    // Re-sync instanced cells & lines whenever simulation data or topology updates
    useEffect(() => {
      threeHandlesRef.current?.syncCells();
    }, [dataVersion, topology, W, H, showEmptySea]);

    useEffect(() => {
      threeHandlesRef.current?.syncOpacity(surfaceOpacity);
    }, [surfaceOpacity]);

    useEffect(() => {
      const container = mountRef.current;
      if (!container) return;

      // 1. Software WebGL probe
      const probeCanvas = document.createElement('canvas');
      const probeGl = probeCanvas.getContext('webgl2') || probeCanvas.getContext('webgl');
      const debugExt = probeGl?.getExtension('WEBGL_debug_renderer_info');
      const glRenderer = debugExt
        ? String(probeGl?.getParameter(debugExt.UNMASKED_RENDERER_WEBGL) ?? '')
        : '';
      const isSoftwareGl = /swiftshader|llvmpipe|software|mesa/i.test(glRenderer);

      // 2. Renderer, Scene, Camera
      const width = Math.max(320, container.clientWidth);
      const height = Math.max(260, container.clientHeight);

      const renderer = new THREE.WebGLRenderer({
        antialias: !isSoftwareGl,
        powerPreference: 'high-performance',
        alpha: false,
      });
      renderer.setPixelRatio(isSoftwareGl ? 1 : Math.min(window.devicePixelRatio, 2));
      renderer.setSize(width, height);
      renderer.toneMapping = THREE.ACESFilmicToneMapping;
      renderer.toneMappingExposure = 0.96;
      if (!isSoftwareGl) {
        renderer.shadowMap.enabled = true;
        renderer.shadowMap.type = THREE.PCFShadowMap;
      }
      renderer.domElement.style.display = 'block';
      renderer.domElement.style.width = '100%';
      renderer.domElement.style.height = '100%';
      container.appendChild(renderer.domElement);

      const scene = new THREE.Scene();
      scene.background = new THREE.Color(0x070a12);
      scene.fog = new THREE.FogExp2(0x070a12, 0.0115);

      const pmrem = new THREE.PMREMGenerator(renderer);
      const roomEnv = new RoomEnvironment();
      const envRT = pmrem.fromScene(roomEnv, 0.04);
      scene.environment = envRT.texture;
      scene.environmentIntensity = 0.72;
      roomEnv.dispose();
      pmrem.dispose();

      const camera = new THREE.PerspectiveCamera(44, width / height, 0.1, 220);
      camera.position.set(0, 21, 31);

      const controls = new OrbitControls(camera, renderer.domElement);
      controls.enableDamping = true;
      controls.dampingFactor = 0.08;
      controls.minDistance = 6;
      controls.maxDistance = 85;
      controls.maxPolarAngle = Math.PI * 0.92;
      controls.target.set(0, 0, 0);
      controls.update();

      // 3. Lighting Setup
      const hemi = new THREE.HemisphereLight(0xb8d4ff, 0x0f1628, 0.55);
      scene.add(hemi);

      const keyLight = new THREE.DirectionalLight(0xfff1d6, 2.2);
      keyLight.position.set(22, 34, 18);
      if (!isSoftwareGl) {
        keyLight.castShadow = true;
        keyLight.shadow.mapSize.set(1024, 1024);
        keyLight.shadow.camera.near = 2;
        keyLight.shadow.camera.far = 90;
        keyLight.shadow.camera.left = -24;
        keyLight.shadow.camera.right = 24;
        keyLight.shadow.camera.top = 24;
        keyLight.shadow.camera.bottom = -24;
        keyLight.shadow.bias = -0.0005;
      }
      scene.add(keyLight);

      const rimLight = new THREE.DirectionalLight(0x38bdf8, 1.05);
      rimLight.position.set(-26, 12, -22);
      scene.add(rimLight);

      // 4. Studio Stage Guides (Horn Torus core + Grounded plinth/grid)
      const torusGuideGroup = new THREE.Group();
      const torusWireGeo = new THREE.TorusGeometry(TORUS_R, TORUS_r - 0.08, 40, 88);
      torusWireGeo.rotateX(Math.PI / 2);
      const torusCoreMat = new THREE.MeshStandardMaterial({
        color: 0x0c1220,
        roughness: 0.78,
        metalness: 0.25,
      });
      const torusCoreMesh = new THREE.Mesh(torusWireGeo, torusCoreMat);
      torusGuideGroup.add(torusCoreMesh);

      const eqRingGeo = new THREE.RingGeometry(TORUS_R + TORUS_r + 1.4, TORUS_R + TORUS_r + 1.48, 96);
      eqRingGeo.rotateX(-Math.PI / 2);
      const eqRingMat = new THREE.MeshBasicMaterial({
        color: 0x1e3a5f,
        side: THREE.DoubleSide,
        transparent: true,
        opacity: 0.55,
      });
      torusGuideGroup.add(new THREE.Mesh(eqRingGeo, eqRingMat));
      scene.add(torusGuideGroup);

      const reliefGuideGroup = new THREE.Group();
      const plinthGeo = new THREE.BoxGeometry(36.5, 0.4, 24.5);
      const plinthMat = new THREE.MeshStandardMaterial({
        color: 0x0b101c,
        roughness: 0.85,
        metalness: 0.2,
      });
      const plinthMesh = new THREE.Mesh(plinthGeo, plinthMat);
      plinthMesh.position.y = -0.35;
      if (!isSoftwareGl) plinthMesh.receiveShadow = true;
      reliefGuideGroup.add(plinthMesh);

      const gridHelper = new THREE.GridHelper(38, 19, 0x1e293b, 0x111827);
      gridHelper.position.y = -0.14;
      reliefGuideGroup.add(gridHelper);
      scene.add(reliefGuideGroup);

      // Strata guide frames
      const strataGuideGroup = new THREE.Group();
      const strataFrameGeo = new THREE.PlaneGeometry(35.5, 22.5);
      strataFrameGeo.rotateX(-Math.PI / 2);
      const strataColors = [0x3b82f6, 0x22c55e, 0xef4444, 0xeab308];
      const strataMats: THREE.MeshBasicMaterial[] = [];
      for (let b = 0; b < 4; b++) {
        const mat = new THREE.MeshBasicMaterial({
          color: strataColors[b],
          transparent: true,
          opacity: 0.06,
          side: THREE.DoubleSide,
          depthWrite: false,
        });
        strataMats.push(mat);
        const plane = new THREE.Mesh(strataFrameGeo, mat);
        plane.position.y = STRATA_Y[b] - 0.12;
        strataGuideGroup.add(plane);
      }
      scene.add(strataGuideGroup);

      // 5. Instanced Concentrated-Glow Light Orbs (zero tangible surface, zero reflection)
      const MAX_INSTANCES = 112 * 72 * 4;
      const cellUniforms = { uTime: { value: 0 } };
      const cellGeo = new THREE.SphereGeometry(0.5, isSoftwareGl ? 12 : 18, isSoftwareGl ? 10 : 14);
      const cellMat = new THREE.MeshBasicMaterial({
        color: 0xffffff,
        transparent: true,
        opacity: 1.0,
        blending: THREE.AdditiveBlending,
        depthWrite: false,
      });
      cellMat.customProgramCacheKey = () => 'light-orb-v3';
      cellMat.onBeforeCompile = (shader) => {
        shader.uniforms.uTime = cellUniforms.uTime;
        shader.vertexShader = shader.vertexShader
          .replace(
            '#include <common>',
            `#include <common>
            varying vec3 vOrbViewNormal;
            varying vec3 vOrbViewPos;
            varying float vOrbPhase;`,
          )
          .replace(
            '#include <project_vertex>',
            `#include <project_vertex>
            vec3 orbObjN = normalize( normal );
            #ifdef USE_INSTANCING
              vOrbViewNormal = normalize( mat3( modelViewMatrix ) * ( mat3( instanceMatrix ) * orbObjN ) );
              vOrbPhase = dot( instanceMatrix[3].xyz, vec3( 0.73, 1.19, 0.53 ) );
            #else
              vOrbViewNormal = normalize( mat3( modelViewMatrix ) * orbObjN );
              vOrbPhase = 0.0;
            #endif
            vOrbViewPos = -mvPosition.xyz;`,
          );
        shader.fragmentShader = shader.fragmentShader
          .replace(
            '#include <common>',
            `#include <common>
            uniform float uTime;
            varying vec3 vOrbViewNormal;
            varying vec3 vOrbViewPos;
            varying float vOrbPhase;`,
          )
          .replace(
            '#include <color_fragment>',
            `#include <color_fragment>
            vec3 orbN = normalize( vOrbViewNormal );
            vec3 orbV = normalize( vOrbViewPos );
            float ndv = abs( dot( orbN, orbV ) );
            float r2 = max( 0.0, 1.0 - ndv * ndv );
            float tightHeart = exp( -r2 * 15.0 );
            float innerBody = exp( -r2 * 4.8 );
            float outerMist = exp( -r2 * 1.8 );
            float orbFade = smoothstep( 1.0, 0.54, r2 );
            float orbPulse = 0.93 + 0.07 * sin( uTime * 2.1 + vOrbPhase );
            vec3 coreTint = mix( diffuseColor.rgb, vec3( 1.0 ), 0.28 * tightHeart );
            diffuseColor.rgb = coreTint * ( 0.72 * tightHeart + 0.46 * innerBody + 0.14 * outerMist ) * orbFade * orbPulse;`,
          );
      };
      const cellMesh = new THREE.InstancedMesh(cellGeo, cellMat, MAX_INSTANCES);
      cellMesh.frustumCulled = false;
      cellMesh.count = 0;
      scene.add(cellMesh);

      // Parallel lookup table mapping instanceId -> grid cell index
      const instanceToCellIdx = new Int32Array(MAX_INSTANCES);

      // 5b. Flowing Central-Glow Coherence Tethers (view-aligned cylindrical billboard, soft & diffuse)
      const bridgeGlowGeo = new THREE.BufferGeometry();
      const bVerts = new Float32Array([
        -0.5, -0.5, 0,
         0.5, -0.5, 0,
         0.5,  0.5, 0,
        -0.5,  0.5, 0,
      ]);
      bridgeGlowGeo.setAttribute('position', new THREE.BufferAttribute(bVerts, 3));
      bridgeGlowGeo.setIndex([0, 1, 2, 0, 2, 3]);

      const bridgeGlowMat = new THREE.MeshBasicMaterial({
        color: 0xffffff,
        transparent: true,
        opacity: 0.86,
        blending: THREE.AdditiveBlending,
        depthWrite: false,
        side: THREE.DoubleSide,
      });
      bridgeGlowMat.customProgramCacheKey = () => 'coherence-glow-v3';
      bridgeGlowMat.onBeforeCompile = (shader) => {
        shader.uniforms.uTime = cellUniforms.uTime;
        shader.vertexShader = shader.vertexShader
          .replace(
            '#include <common>',
            `#include <common>
            varying vec3 vBridgeLocal;
            varying float vBridgePhase;`,
          )
          .replace(
            '#include <begin_vertex>',
            `#include <begin_vertex>
            vBridgeLocal = position;
            #ifdef USE_INSTANCING
              vBridgePhase = dot( instanceMatrix[3].xyz, vec3( 0.81, 1.13, 0.67 ) );
            #else
              vBridgePhase = 0.0;
            #endif`,
          )
          .replace(
            '#include <project_vertex>',
            `#ifdef USE_INSTANCING
              vec3 wMid = instanceMatrix[3].xyz;
              vec3 axisVec = instanceMatrix[0].xyz;
              float haloWidth = length( instanceMatrix[1].xyz );
              vec3 axisDir = normalize( axisVec + vec3( 1e-5, 0.0, 0.0 ) );
              vec3 toCam = normalize( cameraPosition - wMid );
              vec3 rawSide = cross( toCam, axisDir );
              float sideLen = length( rawSide );
              vec3 sideDir = sideLen > 1e-4 ? rawSide / sideLen : normalize( instanceMatrix[2].xyz + vec3( 0.0, 0.0, 1e-5 ) );
              vec3 wPos = wMid + axisVec * position.x + sideDir * ( position.y * haloWidth );
              vec4 mvPosition = viewMatrix * vec4( wPos, 1.0 );
              gl_Position = projectionMatrix * mvPosition;
            #else
              #include <project_vertex>
            #endif`,
          );
        shader.fragmentShader = shader.fragmentShader
          .replace(
            '#include <common>',
            `#include <common>
            uniform float uTime;
            varying vec3 vBridgeLocal;
            varying float vBridgePhase;`,
          )
          .replace(
            '#include <color_fragment>',
            `#include <color_fragment>
            float px = vBridgeLocal.x;
            float py = abs( vBridgeLocal.y );
            float spanMask = smoothstep( 0.36, 0.23, abs( px ) );
            float flare = mix( 0.22, 0.38, smoothstep( 0.0, 0.25, abs( px ) ) );
            float streamRad = py / flare;
            float flowWave = 0.84 + 0.16 * sin( px * 14.0 - uTime * 2.6 + vBridgePhase );
            float bridgeCore = 0.72 * exp( -streamRad * streamRad * 6.0 ) * flowWave;
            float softMist = 0.30 * exp( -streamRad * streamRad * 2.1 );
            float edgeFade = smoothstep( 0.5, 0.08, max( abs( px ), py ) );
            float glowShape = spanMask * ( bridgeCore + softMist ) * edgeFade;
            diffuseColor.rgb *= glowShape;`,
          );
      };
      const glowBridgeMesh = new THREE.InstancedMesh(
        bridgeGlowGeo,
        bridgeGlowMat,
        MAX_GLOW_BRIDGES,
      );
      glowBridgeMesh.frustumCulled = false;
      glowBridgeMesh.count = 0;
      scene.add(glowBridgeMesh);

      // Scratch caches for fast adjacency bridge generation (zero allocations per tick)
      const cellPosCache = new Float32Array(112 * 72 * 3);
      const cellScaleCache = new Float32Array(112 * 72);
      const cellActiveCache = new Uint8Array(112 * 72);
      const strataActiveCache = new Uint8Array(112 * 72 * 4);

      // 6. Toroidal Geodesic Beams (LineSegments)
      const beamPositions = new Float32Array(MAX_BEAMS * BEAM_SEGMENTS * 2 * 3);
      const beamColors = new Float32Array(MAX_BEAMS * BEAM_SEGMENTS * 2 * 3);
      const beamGeo = new THREE.BufferGeometry();
      beamGeo.setAttribute('position', new THREE.BufferAttribute(beamPositions, 3));
      beamGeo.setAttribute('color', new THREE.BufferAttribute(beamColors, 3));
      beamGeo.setDrawRange(0, 0);
      const beamMat = new THREE.LineBasicMaterial({
        vertexColors: true,
        transparent: true,
        opacity: 0.95,
      });
      const beamLines = new THREE.LineSegments(beamGeo, beamMat);
      beamLines.frustumCulled = false;
      scene.add(beamLines);

      // 7. Lineage Filaments (Parent -> Child body connections)
      const lineagePositions = new Float32Array(MAX_LINEAGE_EDGES * BEAM_SEGMENTS * 2 * 3);
      const lineageColors = new Float32Array(MAX_LINEAGE_EDGES * BEAM_SEGMENTS * 2 * 3);
      const lineageGeo = new THREE.BufferGeometry();
      lineageGeo.setAttribute('position', new THREE.BufferAttribute(lineagePositions, 3));
      lineageGeo.setAttribute('color', new THREE.BufferAttribute(lineageColors, 3));
      lineageGeo.setDrawRange(0, 0);
      const lineageMat = new THREE.LineBasicMaterial({
        vertexColors: true,
        transparent: true,
        opacity: 0.55,
      });
      const lineageLines = new THREE.LineSegments(lineageGeo, lineageMat);
      lineageLines.frustumCulled = false;
      scene.add(lineageLines);

      // 8. Expanding 3D Ripple Rings (InstancedMesh)
      const rippleGeo = new THREE.RingGeometry(0.65, 0.9, 32);
      rippleGeo.rotateX(-Math.PI / 2);
      const rippleMat = new THREE.MeshBasicMaterial({
        color: 0xffffff,
        side: THREE.DoubleSide,
        transparent: true,
        opacity: 0.85,
        depthWrite: false,
      });
      const rippleMesh = new THREE.InstancedMesh(rippleGeo, rippleMat, MAX_RIPPLES);
      rippleMesh.frustumCulled = false;
      rippleMesh.count = 0;
      scene.add(rippleMesh);

      // 9. Composite Multi-Part Hero Actor: Acting Tip Probe Group
      const probeGroup = new THREE.Group();
      const probeCoreMat = new THREE.MeshStandardMaterial({
        color: 0xfef08a,
        emissive: 0xf59e0b,
        emissiveIntensity: 0.65,
        roughness: 0.2,
        metalness: 0.45,
      });
      const probeCore = new THREE.Mesh(new THREE.SphereGeometry(0.32, 20, 20), probeCoreMat);
      probeGroup.add(probeCore);

      const probeCollarMat = new THREE.MeshStandardMaterial({
        color: 0xe2e8f0,
        roughness: 0.25,
        metalness: 0.8,
      });
      const probeCollar = new THREE.Mesh(
        new THREE.TorusGeometry(0.52, 0.06, 12, 32),
        probeCollarMat,
      );
      probeCollar.rotation.x = Math.PI / 2;
      probeGroup.add(probeCollar);

      const probeGyroMat = new THREE.MeshStandardMaterial({
        color: 0x38bdf8,
        emissive: 0x0ea5e9,
        emissiveIntensity: 0.45,
        roughness: 0.3,
        metalness: 0.65,
      });
      const probeGyro = new THREE.Mesh(new THREE.TorusGeometry(0.72, 0.045, 10, 36), probeGyroMat);
      probeGroup.add(probeGyro);

      const probeNeedle = new THREE.Mesh(
        new THREE.ConeGeometry(0.16, 0.58, 14),
        probeCoreMat,
      );
      probeNeedle.position.y = 0.65;
      probeGroup.add(probeNeedle);

      const probeBeacon = new THREE.Mesh(
        new THREE.RingGeometry(0.84, 0.94, 32),
        new THREE.MeshBasicMaterial({
          color: 0xffffff,
          side: THREE.DoubleSide,
          transparent: true,
          opacity: 0.85,
        }),
      );
      probeBeacon.rotation.x = -Math.PI / 2;
      probeGroup.add(probeBeacon);
      probeGroup.visible = false;
      scene.add(probeGroup);

      // Hover highlight reticle mesh
      const hoverRingGeo = new THREE.RingGeometry(0.45, 0.56, 4);
      hoverRingGeo.rotateX(-Math.PI / 2);
      hoverRingGeo.rotateY(Math.PI / 4);
      const hoverRingMat = new THREE.MeshBasicMaterial({
        color: 0xffffff,
        side: THREE.DoubleSide,
        transparent: true,
        opacity: 0.9,
      });
      const hoverReticle = new THREE.Mesh(hoverRingGeo, hoverRingMat);
      hoverReticle.visible = false;
      scene.add(hoverReticle);

      // Probe target tracking state
      const probeTargetPos = new THREE.Vector3();
      const probeTargetQuat = new THREE.Quaternion();
      let hasActiveTip = false;

      // Camera preset handler
      const presetTargetCamPos = new THREE.Vector3(0, 21, 31);
      const presetTargetLook = new THREE.Vector3(0, 0, 0);
      let cameraTransitioning = false;

      const applyPreset = (preset: CameraPreset, topo: Topology3DMode) => {
        if (topo === 'torus') {
          if (preset === 'top') {
            presetTargetCamPos.set(0, 42, 0.01);
            presetTargetLook.set(0, 0, 0);
          } else if (preset === 'side') {
            presetTargetCamPos.set(0, 3.5, 38);
            presetTargetLook.set(0, 0, 0);
          } else if (preset === 'close') {
            presetTargetCamPos.set(11, 10, 14);
            presetTargetLook.set(3, 0, 3);
          } else {
            presetTargetCamPos.set(0, 23, 33);
            presetTargetLook.set(0, 0, 0);
          }
        } else {
          if (preset === 'top') {
            presetTargetCamPos.set(0, 38, 0.01);
            presetTargetLook.set(0, 0, 0);
          } else if (preset === 'side') {
            presetTargetCamPos.set(0, 8, 36);
            presetTargetLook.set(0, 0, 0);
          } else if (preset === 'close') {
            presetTargetCamPos.set(10, 12, 16);
            presetTargetLook.set(0, 0, 0);
          } else {
            presetTargetCamPos.set(16, 22, 27);
            presetTargetLook.set(0, 0, 0);
          }
        }
        cameraTransitioning = true;
      };

      // Helper to write wrapped / geodesic path segments into a Float32Array
      const writeWrappedPath = (
        posArr: Float32Array,
        colArr: Float32Array,
        cursorVerts: number,
        x0: number,
        y0: number,
        x1: number,
        y1: number,
        W_: number,
        H_: number,
        topo: Topology3DMode,
        baseElev: number,
        archElev: number,
        rCol: number,
        gCol: number,
        bCol: number,
      ): number => {
        const [dx, dy] = torusShortestDelta(x0, y0, x1, y1, W_, H_);
        let vert = cursorVerts;

        for (let s = 0; s < BEAM_SEGMENTS; s++) {
          const t0 = s / BEAM_SEGMENTS;
          const t1 = (s + 1) / BEAM_SEGMENTS;
          const ax = x0 + dx * t0;
          const ay = y0 + dy * t0;
          const bx = x0 + dx * t1;
          const by = y0 + dy * t1;

          // If on planar relief/strata and segment crosses periodic seam, skip cross-screen chord
          if (topo !== 'torus') {
            const wx0 = ((ax % W_) + W_) % W_;
            const wy0 = ((ay % H_) + H_) % H_;
            const wx1 = ((bx % W_) + W_) % W_;
            const wy1 = ((by % H_) + H_) % H_;
            if (Math.abs(wx1 - wx0) > W_ * 0.45 || Math.abs(wy1 - wy0) > H_ * 0.45) {
              continue;
            }
            const elev0 = baseElev + Math.sin(t0 * Math.PI) * archElev;
            const elev1 = baseElev + Math.sin(t1 * Math.PI) * archElev;
            computeSurfaceTransform(wx0, wy0, W_, H_, topo, elev0, _vec3A, _normal);
            computeSurfaceTransform(wx1, wy1, W_, H_, topo, elev1, _vec3B, _normal);
          } else {
            const elev0 = baseElev + Math.sin(t0 * Math.PI) * archElev;
            const elev1 = baseElev + Math.sin(t1 * Math.PI) * archElev;
            computeSurfaceTransform(ax, ay, W_, H_, 'torus', elev0, _vec3A, _normal);
            computeSurfaceTransform(bx, by, W_, H_, 'torus', elev1, _vec3B, _normal);
          }

          const o0 = vert * 3;
          posArr[o0] = _vec3A.x;
          posArr[o0 + 1] = _vec3A.y;
          posArr[o0 + 2] = _vec3A.z;
          colArr[o0] = rCol;
          colArr[o0 + 1] = gCol;
          colArr[o0 + 2] = bCol;

          const o1 = (vert + 1) * 3;
          posArr[o1] = _vec3B.x;
          posArr[o1 + 1] = _vec3B.y;
          posArr[o1 + 2] = _vec3B.z;
          colArr[o1] = rCol * 0.72;
          colArr[o1 + 1] = gCol * 0.72;
          colArr[o1 + 2] = bCol * 0.72;

          vert += 2;
        }
        return vert;
      };

      const syncCells = () => {
        const {
          W: gW,
          H: gH,
          grid: gArr,
          body: bArr,
          nodes: nList,
          activeTipPos: tipPos,
          beams: beamList,
          ripples: rippleList,
          topology: topo,
          showEmptySea: drawEmpty,
        } = latestPropsRef.current;

        torusGuideGroup.visible = topo === 'torus';
        reliefGuideGroup.visible = topo === 'relief';
        strataGuideGroup.visible =
          topo === 'strata' && latestPropsRef.current.surfaceOpacity > 0.01;

        const cellSizeX = topo === 'torus' ? (Math.PI * 2 * TORUS_R) / gW : RELIEF_SPAN_X / gW;
        const cellSizeZ =
          topo === 'torus'
            ? (Math.PI * 2 * TORUS_r) / gH
            : ((RELIEF_SPAN_X * gH) / Math.max(1, gW)) / gH;
        const tileW = Math.min(cellSizeX, cellSizeZ) * 0.84;
        const tileU = cellSizeX * 0.88;
        const tileV = cellSizeZ * 0.88;

        let count = 0;
        let bridgeCount = 0;
        const totalCells = gW * gH;
        cellActiveCache.fill(0);
        if (topo === 'strata') {
          strataActiveCache.fill(0);
        }

        if (topo === 'strata') {
          // Render 4 separated {N, T, F, B} crystal orb planes + body pillars
          for (let y = 0; y < gH; y++) {
            for (let x = 0; x < gW; x++) {
              const idx = y * gW + x;
              const val = gArr[idx];
              const isBody = Boolean(bArr && bArr[idx]);
              if (!val && !isBody && !drawEmpty) continue;

              if (val) {
                for (let b = 0; b < 4; b++) {
                  if ((val & (1 << b)) === 0) continue;
                  if (count >= MAX_INSTANCES) break;
                  computeSurfaceTransform(x, y, gW, gH, 'strata', STRATA_Y[b], _vec3A, _normal);
                  _quat.identity();
                  const orbR = tileW * (isBody ? 1.54 : 1.28);
                  _scale.set(orbR, orbR, orbR);
                  _mat4.compose(_vec3A, _quat, _scale);
                  cellMesh.setMatrixAt(count, _mat4);
                  const atom = ATOMS[b];
                  const boost = isBody ? 0.64 : 0.48;
                  _color.setRGB(
                    Math.min(1, (atom.rgb[0] / 255) * boost),
                    Math.min(1, (atom.rgb[1] / 255) * boost),
                    Math.min(1, (atom.rgb[2] / 255) * boost),
                  );
                  cellMesh.setColorAt(count, _color);
                  instanceToCellIdx[count] = idx;
                  strataActiveCache[idx * 4 + b] = 1;
                  count++;
                }
              } else if (isBody || drawEmpty) {
                if (count >= MAX_INSTANCES) break;
                computeSurfaceTransform(
                  x,
                  y,
                  gW,
                  gH,
                  'strata',
                  isBody ? 0 : STRATA_Y[0] - 0.1,
                  _vec3A,
                  _normal,
                );
                _quat.identity();
                _scale.set(tileW * (isBody ? 0.65 : 0.25), isBody ? 1.8 : 0.14, tileW * (isBody ? 0.65 : 0.25));
                _mat4.compose(_vec3A, _quat, _scale);
                cellMesh.setMatrixAt(count, _mat4);
                _color.setHex(isBody ? 0xd97706 : 0x161f33);
                cellMesh.setColorAt(count, _color);
                instanceToCellIdx[count] = idx;
                count++;
              }
            }
          }

          // Flowing central-glow coherence bridges across same-rail neighbors and vertical bit stacks
          for (let y = 0; y < gH; y++) {
            for (let x = 0; x < gW; x++) {
              const idx = y * gW + x;
              const bodyA = Boolean(bArr && bArr[idx]);
              for (let b = 0; b < 4; b++) {
                if (!strataActiveCache[idx * 4 + b]) continue;
                const atom = ATOMS[b];
                computeSurfaceTransform(x, y, gW, gH, 'strata', STRATA_Y[b], _vec3A, _normal);

                // Horizontal & vertical neighbors on same rail
                for (let d = 0; d < 2; d++) {
                  const nx = x + ADJ_DIRS[d][0];
                  const ny = y + ADJ_DIRS[d][1];
                  if (nx >= gW || ny >= gH) continue;
                  const nIdx = ny * gW + nx;
                  if (!strataActiveCache[nIdx * 4 + b]) continue;
                  if (bridgeCount >= MAX_GLOW_BRIDGES) break;

                  computeSurfaceTransform(nx, ny, gW, gH, 'strata', STRATA_Y[b], _vec3B, _normal);
                  _vec3C.addVectors(_vec3A, _vec3B).multiplyScalar(0.5);
                  _tangentU.subVectors(_vec3B, _vec3A);
                  const dist = _tangentU.length();
                  if (dist > 0.001) {
                    const bodyB = Boolean(bArr && bArr[nIdx]);
                    const shared = popcount4((gArr[idx] || 0) & (gArr[nIdx] || 0));
                    const coherence =
                      bodyA && bodyB
                        ? 0.72 + 0.28 * (shared / 4)
                        : bodyA || bodyB
                          ? 0.44 + 0.34 * (shared / 4)
                          : 0.34 + 0.46 * (shared / 4);

                    _tangentU.divideScalar(dist);
                    _normal.set(0, 1, 0);
                    _tangentV.crossVectors(_tangentU, _normal).normalize();
                    _mat4.makeBasis(_tangentU, _normal, _tangentV);
                    _quat.setFromRotationMatrix(_mat4);

                    const haloWidth = tileW * (1.75 + 1.05 * coherence);
                    _scale.set(dist * 2.0, haloWidth, haloWidth);
                    _mat4.compose(_vec3C, _quat, _scale);
                    glowBridgeMesh.setMatrixAt(bridgeCount, _mat4);
                    const glowMul = coherence * 0.54;
                    _color.setRGB(
                      Math.min(0.85, (atom.rgb[0] / 255) * glowMul),
                      Math.min(0.85, (atom.rgb[1] / 255) * glowMul),
                      Math.min(0.85, (atom.rgb[2] / 255) * glowMul),
                    );
                    glowBridgeMesh.setColorAt(bridgeCount, _color);
                    bridgeCount++;
                  }
                }

                // Vertical stack glow between adjacent active rails (b -> b+1)
                if (b < 3 && strataActiveCache[idx * 4 + b + 1] && bridgeCount < MAX_GLOW_BRIDGES) {
                  computeSurfaceTransform(x, y, gW, gH, 'strata', STRATA_Y[b + 1], _vec3B, _normal);
                  _vec3C.addVectors(_vec3A, _vec3B).multiplyScalar(0.5);
                  _tangentU.set(0, 1, 0);
                  _normal.set(0, 0, 1);
                  _tangentV.set(1, 0, 0);
                  _mat4.makeBasis(_tangentU, _normal, _tangentV);
                  _quat.setFromRotationMatrix(_mat4);
                  const vDist = Math.abs(STRATA_Y[b + 1] - STRATA_Y[b]);
                  const atomNext = ATOMS[b + 1];
                  const vCoherence = bodyA ? 0.78 : 0.46;
                  const haloWidth = tileW * (1.6 + 0.9 * vCoherence);

                  _scale.set(vDist * 1.85, haloWidth, haloWidth);
                  _mat4.compose(_vec3C, _quat, _scale);
                  glowBridgeMesh.setMatrixAt(bridgeCount, _mat4);
                  const glowMul = vCoherence * 0.48;
                  _color.setRGB(
                    Math.min(0.85, ((atom.rgb[0] + atomNext.rgb[0]) / 510) * glowMul),
                    Math.min(0.85, ((atom.rgb[1] + atomNext.rgb[1]) / 510) * glowMul),
                    Math.min(0.85, ((atom.rgb[2] + atomNext.rgb[2]) / 510) * glowMul),
                  );
                  glowBridgeMesh.setColorAt(bridgeCount, _color);
                  bridgeCount++;
                }
              }
            }
          }
        } else {
          // Horn Torus T² (R = r) or 3D Planar Relief: Glowing Orbs
          for (let y = 0; y < gH; y++) {
            const vAngle = ((y + 0.5) / gH) * Math.PI * 2;
            const cosV = Math.cos(vAngle);
            const throatMaxH = topo === 'torus' ? hornThroatMaxElev(cosV) : 99;
            const radialFactor = topo === 'torus' ? Math.max(0.025, 1 + cosV) : 1;

            for (let x = 0; x < gW; x++) {
              const idx = y * gW + x;
              const val = gArr[idx];
              const isBody = Boolean(bArr && bArr[idx]);
              if (!val && !isBody && !drawEmpty) continue;
              if (count >= MAX_INSTANCES) break;

              let isMembrane = false;
              if (isBody && bArr) {
                for (let k = 0; k < 8; k++) {
                  const nx = (x + NB8[k][1] + gW) % gW;
                  const ny = (y + NB8[k][0] + gH) % gH;
                  if (!bArr[ny * gW + nx]) {
                    isMembrane = true;
                    break;
                  }
                }
              }

              const pop = popcount4(val);
              const active = val !== 0 || isBody;
              let orbXZ = tileW * 0.38;
              let orbH = tileW * 0.28;

              if (topo === 'torus') {
                const azimSpan = tileU * radialFactor;
                const baseD = Math.max(0.05, Math.min(tileV, azimSpan * 1.15));
                if (active) {
                  const targetD = baseD * (isBody ? 1.56 : 1.28);
                  const rawR = isBody
                    ? targetD * (1.06 + pop * 0.1 + (isMembrane ? 0.1 : 0))
                    : targetD * (0.96 + pop * 0.08);
                  orbXZ = Math.min(rawR, throatMaxH);
                  orbH = orbXZ;
                } else {
                  orbXZ = Math.min(baseD * 0.42, throatMaxH);
                  orbH = orbXZ;
                }
              } else if (active) {
                orbXZ = tileW * (isBody ? 1.56 + pop * 0.1 + (isMembrane ? 0.1 : 0) : 1.28 + pop * 0.08);
                orbH = orbXZ;
              }

              const centerElev = orbH * 0.38;
              computeSurfaceTransform(x, y, gW, gH, topo, centerElev, _vec3A, _normal);

              if (topo === 'torus') {
                _quat.setFromUnitVectors(_up, _normal);
              } else {
                _quat.identity();
              }

              _scale.set(orbXZ, orbH, orbXZ);
              _mat4.compose(_vec3A, _quat, _scale);
              cellMesh.setMatrixAt(count, _mat4);

              if (!active) {
                _color.setRGB(0.05, 0.08, 0.14);
              } else {
                const intensity = isBody ? (isMembrane ? 0.66 : 0.56) : 0.48;
                const [r, g, b] = mixColor(val || 8, intensity);
                _color.setRGB(r / 255, g / 255, b / 255);

                if (idx < totalCells) {
                  cellActiveCache[idx] = 1;
                  cellPosCache[idx * 3] = _vec3A.x;
                  cellPosCache[idx * 3 + 1] = _vec3A.y;
                  cellPosCache[idx * 3 + 2] = _vec3A.z;
                  cellScaleCache[idx] = orbXZ;
                }
              }
              cellMesh.setColorAt(count, _color);
              instanceToCellIdx[count] = idx;
              count++;
            }
          }

          // Flowing central-glow bridges whose strength indicates cell coherence (no rigid rods)
          for (let y = 0; y < gH; y++) {
            for (let x = 0; x < gW; x++) {
              const idx = y * gW + x;
              if (!cellActiveCache[idx]) continue;

              const rawValA = gArr[idx];
              const valA = rawValA || 8;
              const bodyA = Boolean(bArr && bArr[idx]);
              const [rA, gA, bA] = mixColor(valA, 1.0);

              for (let d = 0; d < ADJ_DIRS.length; d++) {
                const [dx, dy, weight] = ADJ_DIRS[d];
                let nx = x + dx;
                let ny = y + dy;
                if (topo === 'torus') {
                  nx = (nx + gW) % gW;
                  ny = (ny + gH) % gH;
                } else if (nx < 0 || nx >= gW || ny < 0 || ny >= gH) {
                  continue;
                }

                const nIdx = ny * gW + nx;
                if (!cellActiveCache[nIdx]) continue;
                if (bridgeCount >= MAX_GLOW_BRIDGES) break;

                const rawValB = gArr[nIdx];
                const bodyB = Boolean(bArr && bArr[nIdx]);
                const shared = popcount4(rawValA & rawValB);
                let coherence = 0;
                if (bodyA && bodyB) {
                  coherence = 0.72 + 0.28 * (shared / 4);
                } else if (bodyA || bodyB) {
                  coherence = shared > 0 ? 0.42 + 0.34 * (shared / 4) : 0.26;
                } else if (shared > 0) {
                  coherence = 0.34 + 0.48 * (shared / 4);
                }
                if (coherence <= 0.01) continue;

                _vec3A.set(
                  cellPosCache[idx * 3],
                  cellPosCache[idx * 3 + 1],
                  cellPosCache[idx * 3 + 2],
                );
                _vec3B.set(
                  cellPosCache[nIdx * 3],
                  cellPosCache[nIdx * 3 + 1],
                  cellPosCache[nIdx * 3 + 2],
                );
                _vec3C.addVectors(_vec3A, _vec3B).multiplyScalar(0.5);
                _tangentU.subVectors(_vec3B, _vec3A);
                const dist = _tangentU.length();
                if (dist <= 0.001 || dist >= 3.6) continue;

                _tangentU.divideScalar(dist);
                if (topo === 'torus') {
                  const uMid = ((x + dx * 0.5 + 0.5) / gW) * Math.PI * 2;
                  const vMid = ((y + dy * 0.5 + 0.5) / gH) * Math.PI * 2;
                  _normal
                    .set(
                      Math.cos(vMid) * Math.cos(uMid),
                      Math.sin(vMid),
                      Math.cos(vMid) * Math.sin(uMid),
                    )
                    .normalize();
                } else {
                  _normal.set(0, 1, 0);
                }

                _tangentV.crossVectors(_tangentU, _normal);
                if (_tangentV.lengthSq() < 1e-6) {
                  _tangentV.set(0, 0, 1);
                } else {
                  _tangentV.normalize();
                }
                _normal.crossVectors(_tangentV, _tangentU).normalize();
                _mat4.makeBasis(_tangentU, _normal, _tangentV);
                _quat.setFromRotationMatrix(_mat4);

                const avgOrb = 0.5 * (cellScaleCache[idx] + cellScaleCache[nIdx]);
                const valB = rawValB || 8;
                const [rB, gB, bB] = mixColor(valB, 1.0);

                const haloWidth = Math.max(0.18, avgOrb * (1.35 + 0.95 * coherence));
                _scale.set(dist * 2.0, haloWidth, haloWidth);
                _mat4.compose(_vec3C, _quat, _scale);
                glowBridgeMesh.setMatrixAt(bridgeCount, _mat4);

                const glowMul = coherence * weight * 0.54;
                _color.setRGB(
                  Math.min(0.85, ((rA + rB) / 510) * glowMul),
                  Math.min(0.85, ((gA + gB) / 510) * glowMul),
                  Math.min(0.85, ((bA + bB) / 510) * glowMul),
                );
                glowBridgeMesh.setColorAt(bridgeCount, _color);
                bridgeCount++;
              }
            }
          }
        }

        cellMesh.count = count;
        cellMesh.instanceMatrix.needsUpdate = true;
        if (cellMesh.instanceColor) cellMesh.instanceColor.needsUpdate = true;
        cellMesh.computeBoundingSphere();

        glowBridgeMesh.count = bridgeCount;
        glowBridgeMesh.instanceMatrix.needsUpdate = true;
        if (glowBridgeMesh.instanceColor) glowBridgeMesh.instanceColor.needsUpdate = true;
        glowBridgeMesh.computeBoundingSphere();

        // Update Operation Beams (Toroidal Geodesic / Split-Wrapped)
        let beamVerts = 0;
        const activeBeams = beamList.slice(-MAX_BEAMS);
        for (const beam of activeBeams) {
          const alpha = Math.max(0.15, 1 - beam.age / 6);
          const [r, g, b] = mixColor(beam.mask || 8, 1.35 * alpha);
          const baseH = topo === 'torus' ? 0.85 : topo === 'strata' ? 3.8 : 1.15;
          const archH = topo === 'torus' ? 1.4 : 2.1;
          beamVerts = writeWrappedPath(
            beamPositions,
            beamColors,
            beamVerts,
            beam.x0,
            beam.y0,
            beam.x1,
            beam.y1,
            gW,
            gH,
            topo,
            baseH,
            archH,
            r / 255,
            g / 255,
            b / 255,
          );
        }
        beamGeo.setDrawRange(0, beamVerts);
        beamGeo.attributes.position.needsUpdate = true;
        beamGeo.attributes.color.needsUpdate = true;

        // Update Organism Colony Lineage Filaments
        let linVerts = 0;
        const maxNodes = Math.min(nList.length, MAX_LINEAGE_EDGES);
        for (let i = 0; i < maxNodes; i++) {
          const n = nList[i];
          if (n.parent === n.id || !nList[n.parent]) continue;
          const p = nList[n.parent];
          const [r, g, b] = mixColor(n.mask || 8, 0.9);
          const baseH = topo === 'torus' ? 0.72 : topo === 'strata' ? 0.1 : 0.95;
          linVerts = writeWrappedPath(
            lineagePositions,
            lineageColors,
            linVerts,
            p.x,
            p.y,
            n.x,
            n.y,
            gW,
            gH,
            topo,
            baseH,
            0.35,
            r / 255,
            g / 255,
            b / 255,
          );
        }
        lineageGeo.setDrawRange(0, linVerts);
        lineageGeo.attributes.position.needsUpdate = true;
        lineageGeo.attributes.color.needsUpdate = true;

        // Update Expanding 3D Ripple Rings
        let ripCount = 0;
        for (let i = 0; i < Math.min(rippleList.length, MAX_RIPPLES); i++) {
          const rip = rippleList[i];
          const progress = rip.age / Math.max(1, rip.maxAge);
          const radius = 0.7 + progress * 3.4;
          const elev = topo === 'torus' ? 0.55 + progress * 0.25 : topo === 'strata' ? 3.8 : 0.8 + progress * 0.4;
          computeSurfaceTransform(rip.x, rip.y, gW, gH, topo, elev, _vec3A, _normal);
          _quat.setFromUnitVectors(_up, _normal);
          _scale.set(radius, radius, radius);
          _mat4.compose(_vec3A, _quat, _scale);
          rippleMesh.setMatrixAt(ripCount, _mat4);
          const [r, g, b] = mixColor(rip.colorMask || 8, Math.max(0.2, 1.4 - progress));
          _color.setRGB(r / 255, g / 255, b / 255);
          rippleMesh.setColorAt(ripCount, _color);
          ripCount++;
        }
        rippleMesh.count = ripCount;
        rippleMesh.instanceMatrix.needsUpdate = true;
        if (rippleMesh.instanceColor) rippleMesh.instanceColor.needsUpdate = true;

        // Update Target for Acting Tip Probe
        if (tipPos) {
          hasActiveTip = true;
          const elev = topo === 'torus' ? 1.55 : topo === 'strata' ? 4.4 : 2.1;
          computeSurfaceTransform(tipPos[0], tipPos[1], gW, gH, topo, elev, probeTargetPos, _normal);
          probeTargetQuat.setFromUnitVectors(_up, _normal);
          probeGroup.visible = true;
        } else {
          hasActiveTip = false;
          probeGroup.visible = false;
        }
      };

      const syncOpacity = (opacity: number) => {
        // Light orbs remain pure volumetric additive glow independent of surface slider
        cellMat.transparent = true;
        cellMat.opacity = 1.0;
        cellMat.depthWrite = false;

        const isTranslucent = opacity < 0.99;
        torusCoreMesh.visible = opacity > 0.01;
        torusCoreMat.transparent = isTranslucent;
        torusCoreMat.opacity = opacity;
        torusCoreMat.depthWrite = !isTranslucent;
        torusCoreMat.needsUpdate = true;

        plinthMesh.visible = opacity > 0.01;
        plinthMat.transparent = isTranslucent;
        plinthMat.opacity = opacity;
        plinthMat.depthWrite = !isTranslucent;
        plinthMat.needsUpdate = true;

        strataGuideGroup.visible =
          latestPropsRef.current.topology === 'strata' && opacity > 0.01;
        strataMats.forEach((m) => {
          m.opacity = opacity * 0.24;
        });
      };

      torusCoreMesh.renderOrder = 0;
      plinthMesh.renderOrder = 0;
      lineageLines.renderOrder = 1;
      glowBridgeMesh.renderOrder = 2;
      cellMesh.renderOrder = 2;
      beamLines.renderOrder = 3;

      threeHandlesRef.current = {
        renderer,
        scene,
        camera,
        controls,
        applyPreset,
        syncCells,
        syncOpacity,
      };

      // Initial sync
      syncOpacity(latestPropsRef.current.surfaceOpacity);
      syncCells();
      if (hasActiveTip) {
        probeGroup.position.copy(probeTargetPos);
        probeGroup.quaternion.copy(probeTargetQuat);
      }

      // 10. Pointer Raycasting (Hover Lens & Click-to-Inject)
      const raycaster = new THREE.Raycaster();
      const ndc = new THREE.Vector2();
      let downX = 0;
      let downY = 0;
      let dragging = false;

      const pickCellFromPointer = (clientX: number, clientY: number): number | null => {
        const rect = renderer.domElement.getBoundingClientRect();
        if (rect.width <= 0 || rect.height <= 0) return null;
        ndc.x = ((clientX - rect.left) / rect.width) * 2 - 1;
        ndc.y = -((clientY - rect.top) / rect.height) * 2 + 1;
        raycaster.setFromCamera(ndc, camera);
        const hits = raycaster.intersectObject(cellMesh, false);
        if (hits.length === 0 || hits[0].instanceId === undefined) return null;
        return instanceToCellIdx[hits[0].instanceId] ?? null;
      };

      const onPointerDown = (e: PointerEvent) => {
        downX = e.clientX;
        downY = e.clientY;
        dragging = true;
        cameraTransitioning = false;
      };

      const onPointerMove = (e: PointerEvent) => {
        if (dragging && Math.hypot(e.clientX - downX, e.clientY - downY) > 6) {
          hoverReticle.visible = false;
          return;
        }
        const cellIdx = pickCellFromPointer(e.clientX, e.clientY);
        if (cellIdx === null) {
          hoverReticle.visible = false;
          setHovered(null);
          return;
        }
        const { W: gW, H: gH, grid: gArr, body: bArr, nodes: nList, topology: topo } =
          latestPropsRef.current;
        const gx = cellIdx % gW;
        const gy = Math.floor(cellIdx / gW);
        const mask = gArr[cellIdx] ?? 0;
        const isBody = Boolean(bArr && bArr[cellIdx]);
        let isMembrane = false;
        if (isBody && bArr) {
          for (let k = 0; k < 8; k++) {
            const nx = (gx + NB8[k][1] + gW) % gW;
            const ny = (gy + NB8[k][0] + gH) % gH;
            if (!bArr[ny * gW + nx]) {
              isMembrane = true;
              break;
            }
          }
        }
        const matchedNode = nList.find((n) => n.x === gx && n.y === gy);
        setHovered({
          x: gx,
          y: gy,
          mask,
          isBody,
          isMembrane,
          nodeId: matchedNode ? matchedNode.id : null,
        });

        const pop = popcount4(mask);
        const elev =
          topo === 'torus'
            ? (isBody ? 0.55 + pop * 0.34 : 0.25 + pop * 0.24) + 0.15
            : topo === 'strata'
              ? 3.95
              : (isBody ? 0.55 + pop * 0.34 : 0.25 + pop * 0.24) + 0.15;
        computeSurfaceTransform(gx, gy, gW, gH, topo, elev, _vec3C, _normal);
        hoverReticle.position.copy(_vec3C);
        hoverReticle.quaternion.setFromUnitVectors(_up, _normal);
        hoverReticle.visible = true;
      };

      const onPointerUp = (e: PointerEvent) => {
        dragging = false;
        if (Math.hypot(e.clientX - downX, e.clientY - downY) >= 5) return;
        const cellIdx = pickCellFromPointer(e.clientX, e.clientY);
        if (cellIdx === null) return;
        const { W: gW, onCellClick: clickCb } = latestPropsRef.current;
        if (clickCb) {
          const gx = cellIdx % gW;
          const gy = Math.floor(cellIdx / gW);
          clickCb(gx, gy);
        }
      };

      const onPointerLeave = () => {
        dragging = false;
        hoverReticle.visible = false;
        setHovered(null);
      };

      renderer.domElement.addEventListener('pointerdown', onPointerDown);
      renderer.domElement.addEventListener('pointermove', onPointerMove);
      renderer.domElement.addEventListener('pointerup', onPointerUp);
      renderer.domElement.addEventListener('pointerleave', onPointerLeave);

      // 11. ResizeObserver
      const ro = new ResizeObserver((entries) => {
        for (const entry of entries) {
          const w = Math.max(320, Math.floor(entry.contentRect.width));
          const h = Math.max(260, Math.floor(entry.contentRect.height));
          camera.aspect = w / h;
          camera.updateProjectionMatrix();
          renderer.setSize(w, h);
        }
      });
      ro.observe(container);

      // 12. Animation Loop with afterDraw Pacing
      let rafId = 0;
      let timerId: number | null = null;
      let disposed = false;
      let prevTime = performance.now();

      const afterDraw = (fn: (now: number) => void) => {
        if (disposed) return;
        if (isSoftwareGl) {
          timerId = window.setTimeout(() => {
            if (!disposed) rafId = requestAnimationFrame(fn);
          }, 34);
        } else {
          rafId = requestAnimationFrame(fn);
        }
      };

      const animate = (now: number) => {
        if (disposed) return;
        const dt = Math.min(0.05, Math.max(0.001, (now - prevTime) / 1000));
        prevTime = now;

        cellUniforms.uTime.value = now * 0.001;
        bridgeGlowMat.opacity = 0.78 + Math.sin(now * 0.0024) * 0.1;

        // Smoothly damp Hero Probe toward acting tip
        if (hasActiveTip) {
          const k = 10;
          probeGroup.position.x = THREE.MathUtils.damp(
            probeGroup.position.x,
            probeTargetPos.x,
            k,
            dt,
          );
          probeGroup.position.y = THREE.MathUtils.damp(
            probeGroup.position.y,
            probeTargetPos.y,
            k,
            dt,
          );
          probeGroup.position.z = THREE.MathUtils.damp(
            probeGroup.position.z,
            probeTargetPos.z,
            k,
            dt,
          );
          probeGroup.quaternion.slerp(probeTargetQuat, Math.min(1, dt * 10));
          probeGyro.rotation.y += dt * 2.4;
          probeGyro.rotation.x += dt * 1.1;
          const pulse = 1 + Math.sin(now * 0.006) * 0.14;
          probeBeacon.scale.set(pulse, pulse, pulse);
        }

        // Follow-Tip Lens camera target damping
        if (latestPropsRef.current.followTip && hasActiveTip) {
          controls.target.x = THREE.MathUtils.damp(controls.target.x, probeTargetPos.x, 6, dt);
          controls.target.y = THREE.MathUtils.damp(controls.target.y, probeTargetPos.y, 6, dt);
          controls.target.z = THREE.MathUtils.damp(controls.target.z, probeTargetPos.z, 6, dt);
        } else if (cameraTransitioning) {
          camera.position.x = THREE.MathUtils.damp(camera.position.x, presetTargetCamPos.x, 7, dt);
          camera.position.y = THREE.MathUtils.damp(camera.position.y, presetTargetCamPos.y, 7, dt);
          camera.position.z = THREE.MathUtils.damp(camera.position.z, presetTargetCamPos.z, 7, dt);
          controls.target.x = THREE.MathUtils.damp(controls.target.x, presetTargetLook.x, 7, dt);
          controls.target.y = THREE.MathUtils.damp(controls.target.y, presetTargetLook.y, 7, dt);
          controls.target.z = THREE.MathUtils.damp(controls.target.z, presetTargetLook.z, 7, dt);
          if (camera.position.distanceToSquared(presetTargetCamPos) < 0.02) {
            cameraTransitioning = false;
          }
        }

        controls.update();
        renderer.render(scene, camera);
        afterDraw(animate);
      };

      rafId = requestAnimationFrame(animate);

      return () => {
        disposed = true;
        cancelAnimationFrame(rafId);
        if (timerId !== null) clearTimeout(timerId);
        ro.disconnect();
        renderer.domElement.removeEventListener('pointerdown', onPointerDown);
        renderer.domElement.removeEventListener('pointermove', onPointerMove);
        renderer.domElement.removeEventListener('pointerup', onPointerUp);
        renderer.domElement.removeEventListener('pointerleave', onPointerLeave);
        controls.dispose();
        cellGeo.dispose();
        cellMat.dispose();
        bridgeGlowGeo.dispose();
        bridgeGlowMat.dispose();
        beamGeo.dispose();
        beamMat.dispose();
        lineageGeo.dispose();
        lineageMat.dispose();
        rippleGeo.dispose();
        rippleMat.dispose();
        torusWireGeo.dispose();
        torusCoreMat.dispose();
        eqRingGeo.dispose();
        eqRingMat.dispose();
        plinthGeo.dispose();
        plinthMat.dispose();
        strataFrameGeo.dispose();
        strataMats.forEach((m) => m.dispose());
        hoverRingGeo.dispose();
        hoverRingMat.dispose();
        probeGroup.traverse((obj) => {
          if (obj instanceof THREE.Mesh) {
            obj.geometry.dispose();
            if (Array.isArray(obj.material)) {
              obj.material.forEach((m) => m.dispose());
            } else {
              obj.material.dispose();
            }
          }
        });
        envRT.dispose();
        renderer.dispose();
        if (renderer.domElement.parentNode === container) {
          container.removeChild(renderer.domElement);
        }
        threeHandlesRef.current = null;
      };
    }, []);

    const handleCaptureClick = () => {
      const h = threeHandlesRef.current;
      if (!h || !onCaptureFrame) return;
      h.renderer.render(h.scene, h.camera);
      const url = h.renderer.domElement.toDataURL('image/png');
      onCaptureFrame(url);
    };

    const handlePresetClick = (preset: CameraPreset) => {
      setFollowTip(false);
      threeHandlesRef.current?.applyPreset(preset, topology);
    };

    return (
      <div className={`relative w-full overflow-hidden rounded-xl border border-slate-800/90 bg-[#070a12] ${heightClass}`}>
        {/* Isolated WebGL mount container */}
        <div ref={mountRef} className="h-full w-full cursor-grab active:cursor-grabbing" />

        {/* Top-Left Inspection Lens Badge (only visible when hovering a 3D voxel) */}
        <div className="pointer-events-none absolute left-3 top-3 flex flex-col gap-1.5">
          {accentLabel && (
            <div className="rounded-md border border-slate-800 bg-[#090d16]/90 px-2.5 py-1 font-mono text-[10px] text-slate-300">
              {accentLabel}
            </div>
          )}

          {hovered && (
            <div className="rounded-lg border border-cyan-500/40 bg-[#090d16]/95 px-2.5 py-1.5 font-mono text-[11px] text-slate-200 shadow-lg">
              <div className="flex items-center gap-2">
                <Crosshair className="h-3 w-3 text-cyan-400" />
                <span>
                  ({hovered.x}, {hovered.y})
                </span>
                <span className="text-amber-300">
                  {hovered.mask.toString(16)} {maskToSetString(hovered.mask)}
                </span>
              </div>
              <div className="mt-0.5 flex items-center gap-2 text-[10px] text-slate-400">
                <span>VGI {maskToVgiString(hovered.mask)}</span>
                <span>·</span>
                <span className={hovered.isBody ? 'text-emerald-300' : 'text-slate-400'}>
                  {hovered.isMembrane ? 'MEMBRANE' : hovered.isBody ? 'BODY' : 'SEA'}
                </span>
                {hovered.nodeId !== null && (
                  <>
                    <span>·</span>
                    <span className="text-cyan-300">node #{hovered.nodeId}</span>
                  </>
                )}
              </div>
              {describeCell && (() => {
                const desc = describeCell(hovered.x, hovered.y, hovered.mask);
                if (!desc) return null;
                return (
                  <div className="mt-1 border-t border-slate-800/80 pt-1 text-[10px] text-amber-200">
                    <div>{desc.label}</div>
                    {desc.detail && <div className="text-slate-400">{desc.detail}</div>}
                  </div>
                );
              })()}
            </div>
          )}
        </div>

        {/* Top-Right Compact Hint */}
        <div className="pointer-events-none absolute right-3 top-3 rounded-md border border-slate-800/80 bg-[#090d16]/85 px-2 py-1 font-mono text-[10px] text-slate-400">
          {clickHint}
        </div>

        {/* Collapsible Bottom Control Dock (no backdrop-blur over WebGL) */}
        <div className="absolute bottom-3 left-1/2 flex max-w-[96%] -translate-x-1/2 flex-wrap items-center justify-center gap-1.5 rounded-xl border border-slate-800 bg-[#0b0f18]/95 px-2.5 py-1.5 shadow-xl">
          {!dockCollapsed ? (
            <>
              <div className="flex items-center gap-1 border-r border-slate-800 pr-2">
                <button
                  onClick={() => onTopologyChange('torus')}
                  className={`inline-flex items-center gap-1 rounded-md px-2 py-1 font-mono text-[11px] transition ${
                    topology === 'torus'
                      ? 'bg-amber-500/20 text-amber-200'
                      : 'text-slate-400 hover:bg-slate-800 hover:text-slate-200'
                  }`}
                  title="Perfect Horn Torus (R = r) manifold"
                >
                  <Orbit className="h-3 w-3" />
                  Horn Torus
                </button>
                <button
                  onClick={() => onTopologyChange('relief')}
                  className={`inline-flex items-center gap-1 rounded-md px-2 py-1 font-mono text-[11px] transition ${
                    topology === 'relief'
                      ? 'bg-emerald-500/20 text-emerald-200'
                      : 'text-slate-400 hover:bg-slate-800 hover:text-slate-200'
                  }`}
                  title="3D Lattice Heightfield"
                >
                  <Compass className="h-3 w-3" />
                  3D Relief
                </button>
                <button
                  onClick={() => onTopologyChange('strata')}
                  className={`inline-flex items-center gap-1 rounded-md px-2 py-1 font-mono text-[11px] transition ${
                    topology === 'strata'
                      ? 'bg-cyan-500/20 text-cyan-200'
                      : 'text-slate-400 hover:bg-slate-800 hover:text-slate-200'
                  }`}
                  title="Stratified 4-Rail {N,T,F,B} Planes"
                >
                  <Layers className="h-3 w-3" />
                  4-Rail Cube
                </button>
              </div>

              <div className="flex items-center gap-1 border-r border-slate-800 pr-2 font-mono text-[10px]">
                {(['iso', 'top', 'side', 'close'] as CameraPreset[]).map((p) => (
                  <button
                    key={p}
                    onClick={() => handlePresetClick(p)}
                    className="rounded px-1.5 py-1 uppercase text-slate-400 transition hover:bg-slate-800 hover:text-slate-100"
                  >
                    {p}
                  </button>
                ))}
              </div>

              <div
                className="flex items-center gap-1.5 border-r border-slate-800 pr-2 font-mono text-[10px] text-slate-400"
                title="Adjust manifold surface transparency (active cells stay opaque)"
              >
                <span>Surface</span>
                <input
                  type="range"
                  min={0}
                  max={100}
                  value={Math.round(surfaceOpacity * 100)}
                  onChange={(e) => setSurfaceOpacity(Number(e.target.value) / 100)}
                  className="w-14 accent-cyan-400"
                />
                <span className="w-7 text-right text-cyan-300">
                  {Math.round(surfaceOpacity * 100)}%
                </span>
              </div>

              {activeTipPos && (
                <button
                  onClick={() => setFollowTip((f) => !f)}
                  className={`inline-flex items-center gap-1 rounded-md px-2 py-1 font-mono text-[11px] transition ${
                    followTip
                      ? 'bg-cyan-500/20 text-cyan-200'
                      : 'text-slate-400 hover:bg-slate-800 hover:text-slate-200'
                  }`}
                  title="Follow acting tip in 3D"
                >
                  <Eye className="h-3 w-3" />
                  Follow Tip
                </button>
              )}

              {onCaptureFrame && (
                <button
                  onClick={handleCaptureClick}
                  className="inline-flex items-center gap-1 rounded-md border border-amber-500/40 bg-amber-500/15 px-2.5 py-1 font-mono text-[11px] text-amber-200 transition hover:bg-amber-500/25"
                >
                  <Camera className="h-3 w-3" />
                  Capture
                </button>
              )}
            </>
          ) : null}

          <button
            onClick={() => setDockCollapsed((c) => !c)}
            className="rounded-md p-1 text-slate-400 hover:bg-slate-800 hover:text-slate-200"
            title={dockCollapsed ? 'Expand 3D controls' : 'Collapse 3D controls'}
          >
            <Maximize2 className="h-3.5 w-3.5" />
          </button>
        </div>
      </div>
    );
  },
);

Organism3DCanvas.displayName = 'Organism3DCanvas';
