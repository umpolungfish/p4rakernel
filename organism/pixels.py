#!/usr/bin/env python3
"""Pixel viewer for the native dialetheic organism — Game of Life mode.

The organism is presented as what it already is: a cellular automaton.
One pixel = one Belnap cell. The body grows on a 2D grid the way a Life
pattern grows — each new compartment is born on a free cell adjacent to
its parent, flashes at birth, and settles into its attention color. The
acting tip glides across the colony leaving a fading trail. The 64-cell
FDE instruction clock sweeps along the bottom membrane, its carries
moving like a blinker.

Belnap FOUR is the CA alphabet:

    [0,0] N dark   [1,0] T green   [0,1] F red   [1,1] B yellow

Data source is the organism's own receipt, `return.json`, under
`measurements/organism_cli/runs/<id>/`. The runtime is not modified.

Modes:
  replay  animate a finished run action by action (default)
  live    watch the runs directory and animate new runs as they land
  grow    run `cli.py grow --steps N`, then animate it
  detail  the instrument-panel view (prediction rasters, programs, VGI)
"""
import argparse
import json
import os
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUNS = HERE.parent / 'measurements/organism_cli/runs'

N_COLOR = (58, 58, 72)
T_COLOR = (70, 225, 130)
F_COLOR = (240, 90, 90)
B_COLOR = (245, 215, 70)
J_COLOR = {(0, 0): N_COLOR, (1, 0): T_COLOR, (0, 1): F_COLOR, (1, 1): B_COLOR}
BIRTH = (255, 255, 255)
TRAIL = (110, 95, 40)

ALT_ON, ALT_OFF = '\x1b[?1049h', '\x1b[?1049l'
HIDE, SHOW = '\x1b[?25l', '\x1b[?25h'
HOME = '\x1b[H'
CLEAR = '\x1b[2J'
RESET = '\x1b[0m'


def fg(c):
    return '\x1b[38;2;%d;%d;%dm' % c


def bg(c):
    return '\x1b[48;2;%d;%d;%dm' % c


def judge_color(v):
    return J_COLOR[(v[0], v[1])]


def scale(c, k):
    return (min(255, int(c[0] * k)), min(255, int(c[1] * k)), min(255, int(c[2] * k)))


def heat(v):
    t = max(-1.0, min(1.0, v))
    if t >= 0:
        return (int(30 + 40 * t), int(60 + 165 * t), int(60 + 40 * t))
    return (int(60 + 40 * -t), int(60 + 30 * -t), int(200 + 55 * -t))


class Frame:
    """A text pixel grid: each cell is a half-block pair (top, bottom)."""

    def __init__(self, cols, pixel_rows):
        self.cols = cols
        self.rows = (pixel_rows + 1) // 2
        self.grid = [[None, None] for _ in range(self.rows * cols)]

    def pixel(self, x, y, color):
        row, half = divmod(y, 2)
        if 0 <= x < self.cols and 0 <= row < self.rows:
            self.grid[row * self.cols + x][half] = color

    def render(self):
        out = [HOME]
        for r in range(self.rows):
            if r:
                out.append('\n')
            for x in range(self.cols):
                top, bot = self.grid[r * self.cols + x]
                if top is None and bot is None:
                    out.append(' ')
                elif bot is None:
                    out.append(fg(top) + '\u2580')
                elif top is None:
                    out.append(fg(bot) + '\u2584')
                elif top == bot:
                    out.append(fg(top) + '\u2588')
                else:
                    out.append(fg(top) + bg(bot) + '\u2580')
                out.append(RESET)
        return ''.join(out)


def cell_str(top, bot):
    if top is None and bot is None:
        return ' '
    if bot is None:
        return fg(top) + '\u2580'
    if top is None:
        return fg(bot) + '\u2584'
    if top == bot:
        return fg(top) + '\u2588'
    return fg(top) + bg(bot) + '\u2580'


def diff_render(prev, cur):
    """Differential frame: move the cursor only to cells whose half-block
    pair changed, so an animated frame repaints a few dozen dots instead of
    strobing the whole screen."""
    out = []
    for r in range(cur.rows):
        x = 0
        while x < cur.cols:
            i = r * cur.cols + x
            if prev.grid[i] == cur.grid[i]:
                x += 1
                continue
            out.append('\x1b[%d;%dH' % (r + 1, x + 1))
            while x < cur.cols and prev.grid[r * cur.cols + x] != cur.grid[r * cur.cols + x]:
                out.append(cell_str(*cur.grid[r * cur.cols + x]))
                x += 1
            out.append(RESET)
    return ''.join(out)


class Screen:
    """Persistent double-buffer: first frame paints fully, later frames
    repaint only what changed, and the status line is rewritten in place."""

    def __init__(self):
        self.prev = None

    def draw(self, fr, status):
        if self.prev is None or self.prev.rows != fr.rows or self.prev.cols != fr.cols:
            out = CLEAR + fr.render()
        else:
            out = diff_render(self.prev, fr)
        self.prev = fr
        out += '\x1b[%d;1H\x1b[2K' % (fr.rows + 1) + status + RESET
        return out


def colony_positions(nodes, w, h):
    """Birth placement: every compartment is born on the nearest free
    cell to its parent — the colony grows outward like a Life pattern."""
    root = min(n['id'] for n in nodes)
    pos = {root: (w // 2, h // 2)}
    occupied = {pos[root]}
    offsets = sorted(((dx, dy) for dx in range(-w, w + 1) for dy in range(-h, h + 1)),
                     key=lambda o: (o[0] * o[0] + o[1] * o[1], __import__('math').atan2(o[1], o[0])))
    for n in sorted(nodes, key=lambda n: n['id']):
        if n['id'] == root:
            continue
        px, py = pos[n['parent']]
        for dx, dy in offsets:
            cand = (px + dx, py + dy)
            if 0 <= cand[0] < w and 0 <= cand[1] < h and cand not in occupied:
                pos[n['id']] = cand
                occupied.add(cand)
                break
    return pos


def build_colony(data, step, cols, cell_h):
    """Life-mode frame at action index `step` (-1 = final state)."""
    actions = data['actions']
    n_act = len(actions)
    final = step < 0
    step = n_act - 1 if final else min(max(step, 0), n_act - 1)
    act = actions[step]
    revealed = len(data['nodes']) if final else step + 2
    nodes = [n for n in data['nodes'] if n['id'] < revealed]
    frontier = set(data['frontier'])
    tip = act['tip']

    clock = act.get('cost_after', {}).get('cells', data['clock']['cells'])
    optimizer = data['learner']['optimizer_clock']

    H = 2 * cell_h                    # colony pixel height
    total = H + 2 + 4                 # + clock row (2px) + trail (4px)
    fr = Frame(cols, total)
    pos = colony_positions(data['nodes'], cols, H)

    # trail: the wake of tips, oldest faintest
    for age, a in enumerate(reversed(actions[max(0, step - 24):step + 1])):
        p = pos.get(a['tip'])
        if p and age:
            fr.pixel(p[0], p[1], scale(TRAIL, 1.0 - age / 26.0))

    # the colony
    for n in nodes:
        p = pos.get(n['id'])
        if not p:
            continue
        nid = n['id']
        if nid == act['tip']:
            col = BIRTH
        elif nid not in frontier:
            col = scale(judge_color(n['attention']), 0.5)
        else:
            col = judge_color(n['attention'])
            if step % 2:                       # frontier shimmer
                col = scale(col, 0.8)
        # birth flash: freshly created cells burn white, then cool
        if nid >= revealed - 3:
            col = scale(BIRTH, 1.0 - (revealed - 1 - nid) / 3.0)
        fr.pixel(p[0], p[1], col)

    # instruction clock membrane: 64 FDE cells, support over refutation
    cy = H
    for i in range(0, 64, 2):
        fr.pixel(i // 2, cy, judge_color(clock[i]))
        fr.pixel(i // 2, cy + 1, judge_color(clock[i + 1]))

    # action wake: change / novelty / fidelity / judgment tracks
    window = actions[max(0, step - cols + 1):step + 1]
    base = H + 2
    for k, a in enumerate(window):
        fr.pixel(k, base, judge_color(a['change']))
        fr.pixel(k, base + 1, judge_color(a['novelty']))
        fr.pixel(k, base + 2, judge_color(a['fidelity']))
        fr.pixel(k, base + 3, judge_color(a['judgment']))

    info = dict(step=n_act if final else step + 1, steps=n_act, nodes=revealed, tip=tip,
                optimizer=optimizer, frontier=len(frontier))
    return fr, info


def tree_layout(nodes, width):
    children = {}
    for n in nodes:
        children.setdefault(n['parent'], []).append(n['id'])
    by_id = {n['id']: n for n in nodes}
    leaves = {}

    def count(i):
        cs = children.get(i, [])
        leaves[i] = sum((count(c) for c in cs), 0) if cs else 1
        return leaves[i]

    root = min(children)
    count(root)
    spans = {}

    def assign(i, x0, x1):
        spans[i] = (x0, x1)
        cx = x0
        tot = max(1, leaves[i])
        for c in children.get(i, []):
            w = (x1 - x0) * leaves[c] // tot
            assign(c, cx, cx + w)
            cx += w

    assign(root, 0, width)
    depth = {root: 0}
    for i in sorted(by_id):
        for c in children.get(i, []):
            depth[c] = depth[i] + 1
    return spans, depth, by_id


def build_detail(data, step, cols):
    """Instrument-panel frame (the previous view, kept under --detail)."""
    actions = data['actions']
    n_act = len(actions)
    step = min(max(step, -1), n_act - 1)
    act = actions[step]
    revealed = step + 2 if step >= 0 else len(data['nodes'])
    nodes = [n for n in data['nodes'] if n['id'] < revealed]
    frontier = set(data['frontier'])
    clock = act.get('cost_after', {}).get('cells', data['clock']['cells'])

    total = 2 * 15
    fr = Frame(cols, total)
    for i in range(0, 64, 2):
        fr.pixel(i // 2, 0, judge_color(clock[i]))
        fr.pixel(i // 2, 1, judge_color(clock[i + 1]))
    spans, depth, by_id = tree_layout(nodes, cols)
    for nid, (x0, x1) in spans.items():
        n = by_id[nid]
        col = judge_color(n['attention'])
        if nid not in frontier and nid != act['tip']:
            col = scale(col, 0.45)
        elif nid == act['tip']:
            col = (255, 255, 255)
        for x in range(x0, min(x1, cols)):
            fr.pixel(x, 4 + depth[nid], col)
    window = actions[max(0, step - cols + 2):step + 1]
    for k, a in enumerate(window):
        fr.pixel(k, 12, judge_color(a['change']))
        fr.pixel(k, 13, judge_color(a['novelty']))
        fr.pixel(k, 14, judge_color(a['fidelity']))
        fr.pixel(k, 15, judge_color(a['judgment']))
    for r_idx, rule in enumerate(data['rules'][:6]):
        y = 17 + r_idx
        fr.pixel(0, y, judge_color(rule['experience']))
        fr.pixel(1, y, judge_color(rule['fidelity']))
        pred = act.get('prediction_after') if (step >= 0 and act['rule'] == r_idx) else rule['prediction']
        for s in range(16):
            entry = pred[s] if s < len(pred) else []
            fr.pixel(3 + s, y, (50, 90, 220) if entry else N_COLOR)
    params = data['learner']['parameters']
    base = 24
    rows = (total - base) // 2
    if rows > 0:
        buckets = cols * rows
        per = max(1, len(params) // buckets)
        for b in range(min(buckets, (len(params) + per - 1) // per)):
            chunk = params[b * per:(b + 1) * per]
            fr.pixel(b % cols, base + b // cols, heat(sum(chunk) / len(chunk)))
    info = dict(step=n_act if step < 0 else step + 1, steps=n_act, nodes=revealed, tip=act['tip'],
                optimizer=data['learner']['optimizer_clock'], frontier=len(frontier))
    return fr, info


def status_line(info, run_id):
    return ('run %s  step %d/%d  colony %d  frontier %d  tip %d  optimizer %d' %
            (run_id, info['step'], info['steps'], info['nodes'],
             info['frontier'], info['tip'], info['optimizer']))


def play(data, run_id, args):
    ts = shutil.get_terminal_size((100, 34))
    cols = min(args.width, ts.columns)
    cell_h = max(4, (ts.lines - 3) // 2)
    actions = data['actions']
    indices = range(len(actions)) if not args.once else [-1]
    screen = Screen()
    while True:
        for i in indices:
            if args.detail:
                fr, info = build_detail(data, i, cols)
            else:
                fr, info = build_colony(data, i, cols, cell_h)
            sys.stdout.write(screen.draw(fr, status_line(info, run_id)) + '\n')
            sys.stdout.flush()
            if args.fps > 0:
                time.sleep(1.0 / args.fps)
        if not args.loop:
            break
        if args.fps > 0:
            time.sleep(2.0)


def newest_return():
    runs = sorted(RUNS.glob('*/return.json'), key=lambda p: p.stat().st_mtime)
    return runs[-1] if runs else None


def cmd_replay(args):
    path = Path(args.file) if args.file else newest_return()
    if not path or not path.exists():
        sys.exit('no return.json found; run the organism first')
    data = json.loads(path.read_text())
    play(data, path.parent.name, args)


def cmd_live(args):
    seen_run, seen_actions = None, 0
    screen = Screen()
    sys.stdout.write(ALT_ON + HIDE)
    try:
        while True:
            path = newest_return()
            if path is None:
                time.sleep(1.0)
                continue
            data = json.loads(path.read_text())
            n = len(data['actions'])
            if path != seen_run:
                seen_run, seen_actions = path, 0
            if n > seen_actions:
                ts = shutil.get_terminal_size((100, 34))
                cols = min(args.width, ts.columns)
                cell_h = max(4, (ts.lines - 3) // 2)
                for i in range(seen_actions, n):
                    fr, info = build_colony(data, i, cols, cell_h)
                    sys.stdout.write(screen.draw(fr, status_line(info, path.parent.name)) + '\n')
                    sys.stdout.flush()
                    if args.fps > 0:
                        time.sleep(1.0 / args.fps)
                seen_actions = n
            time.sleep(1.0)
    except KeyboardInterrupt:
        pass
    finally:
        sys.stdout.write(SHOW + ALT_OFF + RESET)
        sys.stdout.flush()


def cmd_grow(args):
    subprocess.run([sys.executable, str(HERE / 'cli.py'), 'grow',
                    '--steps', str(args.steps), '--mask', str(args.mask)], check=False)
    path = newest_return()
    if not path:
        sys.exit('grow produced no return')
    data = json.loads(path.read_text())
    play(data, path.parent.name, args)


# ---------------- SIXTEEN_3 Life ----------------

# Kernel membership bit weights (organism README): N=1, T=2, F=4, B=8.
NB_OFF = [(dy, dx) for dy in (-1, 0, 1) for dx in (-1, 0, 1) if (dy, dx) != (0, 0)]


def nb_counts(grid, W, H, x, y):
    nN = nT = nF = nB = 0
    for dy, dx in NB_OFF:
        s = grid[((y + dy) % H) * W + ((x + dx) % W)]
        if s & 1: nN += 1
        if s & 2: nT += 1
        if s & 4: nF += 1
        if s & 8: nB += 1
    return nN, nT, nF, nB


def step_monotone(grid, W, H):
    """Monotone bootstrap Life, in kernel naming via the canonical transport
    (kernel falsity = VGI constructivity):
        B <- B v #B>=2 v #T>=2      (retention, bootstrap, T-coupling)
        T <- T v #T>=2
        F <- F v #F>=2 v #N>=2
        N <- N v #N>=2
    Monotone in <=i; retention makes Phi(C) >= C, so the trajectory is an
    increasing chain with the Tarski LFP above C0."""
    out = list(grid)
    for y in range(H):
        for x in range(W):
            nN, nT, nF, nB = nb_counts(grid, W, H, x, y)
            ns = grid[y * W + x]
            if nB >= 2 or nT >= 2: ns |= 8
            if nF >= 2 or nN >= 2: ns |= 4
            if nT >= 2: ns |= 2
            if nN >= 2: ns |= 1
            out[y * W + x] = ns
    return out


def step_conway(grid, W, H):
    """Conway B3/S23 lifted independently to each of the four layers.
    Exact embedding of ordinary Life on {empty, {T}}."""
    out = [0] * (W * H)
    for y in range(H):
        for x in range(W):
            nN, nT, nF, nB = nb_counts(grid, W, H, x, y)
            s = grid[y * W + x]
            ns = 0
            for bit, n, c in ((1, nN, s & 1), (2, nT, s & 2),
                              (4, nF, s & 4), (8, nB, s & 8)):
                if n == 3 or (c and n == 2):
                    ns |= bit
            out[y * W + x] = ns
    return out


def seed_organism(file, W, H):
    """Seed the grid from the organism's latest run receipt: every
    compartment is placed at its colony position and set to its membership
    mask; collisions join informationally."""
    path = Path(file) if file else newest_return()
    if not path or not path.exists():
        raise SystemExit('no return.json found; run the organism first')
    data = json.loads(path.read_text())
    by_id = {n['id']: n for n in data['nodes']}
    grid = [0] * (W * H)
    for nid, (px, py) in colony_positions(data['nodes'], W, H).items():
        node = by_id[nid]
        grid[py * W + px] |= node['state'] or node['boundary']
    return grid


def seed_grid(name, W, H, args_file=None):
    g = [0] * (W * H)
    cx, cy = W // 2, H // 2
    if name == 'bcluster':
        g = [1] * (W * H)                       # N sea
        g[cy * W + cx] = 8                      # two adjacent B cells
        g[cy * W + cx + 1] = 8
    elif name == 'phases':
        g = [1] * (W * H)                       # N sea
        for y in range(H):
            for x in range(W):
                if x < W // 3: g[y * W + x] = 2          # T-cluster
                elif x > 2 * W // 3: g[y * W + x] = 4    # F-cluster
    elif name == 'upgrade':
        g = [8] * (W * H)                       # B sea  (VGI: T-sea)
        for y in range(cy - 2, cy + 3):
            for x in range(cx - 3, cx + 4):
                g[(y % H) * W + (x % W)] = 2    # T-cluster (VGI: t-cluster)
    elif name == 'glider':
        for dy, dx in ((0, 1), (1, 2), (2, 0), (2, 1), (2, 2)):
            g[((cy + dy) % H) * W + ((cx + dx) % W)] = 2
    elif name == 'organism':
        return seed_organism(args_file, W, H)
    elif name == 'random':
        import random
        g = [random.randrange(16) for _ in range(W * H)]
    else:
        raise SystemExit('unknown seed: %s' % name)
    return g


QCOL = {1: (45, 80, 220), 2: (60, 210, 90), 4: (225, 70, 70), 8: (235, 225, 90)}
QOFF = (16, 16, 20)


def draw_life(fr, grid, W, H, k=1):
    """One cell = one 2x2 quadrant glyph (one quadrant per generator),
    scaled k pixels per quadrant."""
    for y in range(H):
        for x in range(W):
            s = grid[y * W + x]
            for qy in (0, 1):
                for qx in (0, 1):
                    bit = 1 if (qx, qy) == (0, 0) else 2 if (qx, qy) == (1, 0) \
                        else 4 if (qx, qy) == (0, 1) else 8
                    col = QCOL[bit] if s & bit else QOFF
                    for dy in range(k):
                        for dx in range(k):
                            fr.pixel(k * (2 * x + qx) + dx,
                                     k * (2 * y + qy) + dy, col)


def populations(grid):
    p = [0, 0, 0, 0]
    for s in grid:
        for b in range(4):
            if s & (1 << b):
                p[b] += 1
    return p


def life_selftest(W=30, H=30):
    ok = []
    # 1. user's worked example: S={T,F}, counts nN=3 nT=2 nF=1 nB=3 -> {N,T,B}
    # 9 generator-counts over 8 neighbors: one neighbor carries {N,B}
    small = [0] * 9
    small[4] = 2 | 4                       # center {T,F}
    masks = [1, 1, 1 | 8, 2, 2, 4, 8, 8]   # neighbors: 3N, 2T, 1F, 3B
    for i, off in enumerate(NB_OFF):
        x, y = 1 + off[1], 1 + off[0]
        small[y * 3 + x] = masks[i]
    out = step_conway(small, 3, 3)
    ok.append(('conway lift worked example {T,F}->{N,T,B}', out[4] == 1 | 2 | 8))
    # 2. glider: population 5 forever, translates by (1,1) after 4 generations
    g = seed_grid('glider', W, H)
    g0 = list(g)
    for _ in range(4):
        g = step_conway(g, W, H)
    ok.append(('glider population conserved', populations(g)[1] == 5))
    shifted = all(g[(((y + 1) % H) * W + (x + 1) % W)] == g0[y * W + x]
                  for y in range(H) for x in range(W) if g0[y * W + x])
    ok.append(('glider translates (1,1) per 4 generations', shifted))
    # 3. monotone: chain increasing, B-cluster avalanche reaches LFP within 4|G|
    g = seed_grid('bcluster', 20, 20)
    prev, gen, lfp = g, 0, None
    while gen <= 4 * 20 * 20:
        nxt = step_monotone(prev, 20, 20)
        if not all((prev[i] & ~nxt[i]) == 0 for i in range(len(prev))):
            ok.append(('monotone chain increasing', False))
            break
        if nxt == prev:
            lfp = gen
            break
        prev = nxt
        gen += 1
    ok.append(('bcluster LFP within 4|G| steps', lfp is not None))
    return ok


def cmd_life(args):
    if args.selftest:
        for name, passed in life_selftest():
            print('%s %s' % ('PASS' if passed else 'FAIL', name))
        return
    ts = shutil.get_terminal_size((100, 34))
    cols = min(args.width, ts.columns)
    W = max(8, cols // 2)
    H = max(6, (ts.lines - 3) // 2)
    grid = seed_grid(args.seed, W, H, getattr(args, 'file', None))
    step = step_monotone if args.rule == 'monotone' else step_conway
    bound = 4 * W * H + 16
    sys.stdout.write(ALT_ON + HIDE)
    try:
        prev, gen = None, 0
        screen = Screen()
        while True:
            fr = Frame(W * 2, H * 2)
            draw_life(fr, grid, W, H)
            p = populations(grid)
            line = ('SIXTEEN_3-Life  rule %s  seed %s  gen %d  pops N:%d T:%d F:%d B:%d'
                    % (args.rule, args.seed, gen, p[0], p[1], p[2], p[3]))
            if prev is not None and prev == grid:
                line += '  LFP reached (least fixed point above C0)'
                sys.stdout.write(screen.draw(fr, line) + '\n')
                sys.stdout.flush()
                break
            if args.steps and gen >= args.steps:
                sys.stdout.write(screen.draw(fr, line) + '\n')
                sys.stdout.flush()
                break
            if gen >= bound:
                line += '  step bound reached'
                sys.stdout.write(screen.draw(fr, line) + '\n')
                sys.stdout.flush()
                break
            sys.stdout.write(screen.draw(fr, line) + '\n')
            sys.stdout.flush()
            prev, gen = list(grid), gen + 1
            grid = step(grid, W, H)
            if args.fps > 0:
                time.sleep(1.0 / args.fps)
    except KeyboardInterrupt:
        pass
    finally:
        sys.stdout.write(SHOW + ALT_OFF + RESET)
        sys.stdout.flush()


def step_hybrid(grid, W, H, body):
    """Hybrid dynamics: body cells follow the monotone organism rule
    (retention + bootstrap, information never lost); sea cells run the
    Conway lift (gliders); body B emits a predator field that converts
    adjacent sea cells to B (B-region dominance)."""
    out = [0] * (W * H)
    for y in range(H):
        for x in range(W):
            i = y * W + x
            s = grid[i]
            nN = nT = nF = nB = nbB = 0
            for dy, dx in NB_OFF:
                j = ((y + dy) % H) * W + ((x + dx) % W)
                t = grid[j]
                if t & 1: nN += 1
                if t & 2: nT += 1
                if t & 4: nF += 1
                if t & 8: nB += 1
                if body[j] and (t & 8): nbB += 1
            if body[i]:
                ns = s
                if nB >= 2 or nT >= 2: ns |= 8
                if nF >= 2 or nN >= 2: ns |= 4
                if nT >= 2: ns |= 2
                if nN >= 2: ns |= 1
            else:
                ns = 0
                for bit, n, c in ((1, nN, s & 1), (2, nT, s & 2),
                                  (4, nF, s & 4), (8, nB, s & 8)):
                    if n == 3 or (c and n == 2):
                        ns |= bit
                if nbB >= 2:
                    ns |= 8
            out[i] = ns
    return out


MIX = {1: (0, 70, 170), 2: (0, 170, 70), 4: (180, 50, 50), 8: (210, 190, 70)}
SEA_BG = (10, 10, 16)


def mix_color(s, k=1.0):
    r = g = b = 0
    for bit, c in MIX.items():
        if s & bit:
            r += c[0]; g += c[1]; b += c[2]
    return scale((min(r, 255), min(g, 255), min(b, 255)), k)


def draw_evolve(fr, grid, body, W, H, tip_pos, birth_glow, ripples, gen):
    """Dot rendering: one pixel per cell. The body is the amoeba — bright
    membrane at the sea interface, dimmer cytoplasm inside; the sea runs
    gliders; ripples and birth glows are the event overlays."""
    for y in range(H):
        for x in range(W):
            i = y * W + x
            s = grid[i]
            if body[i]:
                membrane = any(not body[((y + dy) % H) * W + ((x + dx) % W)]
                               for dy, dx in NB_OFF)
                fr.pixel(x, y, mix_color(s, 1.4 if membrane else 0.75))
            elif s:
                fr.pixel(x, y, mix_color(s, 0.55))
            else:
                fr.pixel(x, y, SEA_BG)
    for (px, py), age in birth_glow:
        s = grid[py * W + px] if 0 <= py < H and 0 <= px < W else 0
        glow = mix_color(s or 8, max(0.0, 1.8 - 0.2 * age))
        fr.pixel(px, py, glow)
    for (cx, cy), age in ripples:
        v = scale((140, 140, 190), max(0.0, 1.0 - 0.18 * age))
        for r in range(max(0, age - 1), age + 1):
            for dy in range(-r, r + 1):
                for dx in range(-r, r + 1):
                    if max(abs(dx), abs(dy)) != r:
                        continue
                    x, y = (cx + dx) % W, (cy + dy) % H
                    if not body[y * W + x]:
                        fr.pixel(x, y, v)


def cmd_evolve(args):
    """The amoeba: the organism's own action stream drives a crawling body.
    Every newborn compartment has parent == acting tip (verified on the
    receipt), so each birth extends the pseudopod currently acting; twelve
    tips take turns. The sea runs Conway gliders; body B emits a predator
    halo that eats them; generator revisions molt the local sea (new
    structures), judge revisions ripple, program revisions are routine."""
    ts = shutil.get_terminal_size((100, 34))
    cols = min(args.width, ts.columns)
    W = max(16, cols)
    H = max(12, 2 * (ts.lines - 3))
    sys.stdout.write(ALT_ON + HIDE)
    try:
        screen = Screen()
        run_file = Path(args.file) if args.file else newest_return()
        if not run_file or not run_file.exists():
            sys.exit('no return.json found; run the organism first')
        import random
        grid = [0] * (W * H)
        body = [0] * (W * H)
        for _ in range(args.sea_gliders):        # food: gliders in the T layer
            ox, oy = random.randrange(4, W - 6), random.randrange(4, H - 6)
            for dy, dx in ((0, 1), (1, 2), (2, 0), (2, 1), (2, 2)):
                grid[(oy + dy) * W + (ox + dx)] |= 2
        birth_glow, ripples = [], []
        gen = 0
        molts = 0
        while run_file is not None:
            data = json.loads(run_file.read_text())
            nodes = data['nodes']
            pos = colony_positions(nodes, W, H)
            by_id = {n['id']: n for n in nodes}
            revealed = 0
            for i, act in enumerate(data['actions']):
                tip_pos = pos.get(act['tip'], (W // 2, H // 2))
                while revealed < min(i + 2, len(nodes)):
                    nid = revealed
                    revealed += 1
                    p = pos.get(nid)
                    if p:
                        grid[p[1] * W + p[0]] |= by_id[nid]['state'] or by_id[nid]['boundary']
                        body[p[1] * W + p[0]] = 1
                        birth_glow.append((p, 0))
                if act['generator_before'] != act['generator_after']:
                    molts += 1
                    for dy in range(-4, 5):
                        for dx in range(-4, 5):
                            x, y = (tip_pos[0] + dx) % W, (tip_pos[1] + dy) % H
                            if not body[y * W + x]:
                                grid[y * W + x] = 0
                    ripples.append((tip_pos, 0))
                elif act['judge_before'] != act['judge_after']:
                    ripples.append((tip_pos, 0))
                for _ in range(max(1, args.per_action)):
                    fr = Frame(W, H)
                    draw_evolve(fr, grid, body, W, H, tip_pos, birth_glow, ripples, gen)
                    p = populations(grid)
                    line = ('amoeba  run %s  action %d/%d  gen %d  molts %d  '
                            'pops N:%d T:%d F:%d B:%d  tip %d'
                            % (run_file.parent.name, i + 1, len(data['actions']),
                               gen, molts, p[0], p[1], p[2], p[3], act['tip']))
                    sys.stdout.write(screen.draw(fr, line) + '\n')
                    sys.stdout.flush()
                    grid = step_hybrid(grid, W, H, body)
                    gen += 1
                    birth_glow = [(q, a + 1) for q, a in birth_glow if a < 4]
                    ripples = [(c, a + 1) for c, a in ripples if a < 5]
                    if args.fps > 0:
                        time.sleep(1.0 / args.fps)
            if args.grow:
                subprocess.run([sys.executable, str(HERE / 'cli.py'), 'grow',
                                '--steps', str(args.grow), '--mask', str(args.mask)],
                               check=False)
            # Actions exhausted: idle — the sea keeps drifting while the
            # amoeba watches for a newer or still-growing run.
            poll = 0
            while True:
                fr = Frame(W, H)
                draw_evolve(fr, grid, body, W, H, (W // 2, H // 2),
                            birth_glow, ripples, gen)
                p = populations(grid)
                line = ('amoeba  run %s  idle  gen %d  molts %d  '
                        'pops N:%d T:%d F:%d B:%d  feed: organism pixels feed <N>'
                        % (run_file.parent.name, gen, molts,
                           p[0], p[1], p[2], p[3]))
                sys.stdout.write(screen.draw(fr, line) + '\n')
                sys.stdout.flush()
                grid = step_hybrid(grid, W, H, body)
                gen += 1
                birth_glow = [(q, a + 1) for q, a in birth_glow if a < 4]
                ripples = [(c, a + 1) for c, a in ripples if a < 5]
                if args.fps > 0:
                    time.sleep(1.0 / args.fps)
                poll += 1
                if poll % 3 == 0:
                    newer = newest_return()
                    if newer and newer != run_file:
                        run_file = newer
                        break
                    if len(json.loads(run_file.read_text())['actions']) \
                            > len(data['actions']):
                        break
    except KeyboardInterrupt:
        pass
    finally:
        sys.stdout.write(SHOW + ALT_OFF + RESET)
        sys.stdout.flush()


T_PELLET = (90, 220, 120)
F_PELLET = (220, 90, 90)


def draw_belt(fr, belt, W, H, eaten, alpha):
    """The food belt: the source word's glyph pellets along the bottom.
    `eaten` pellets have been swallowed; `alpha` dims the remainder."""
    x0 = max(0, (W - len(belt)) // 2)
    y = H - 3
    for i, col in enumerate(belt):
        if i >= eaten:
            fr.pixel(x0 + i, y, scale(col, alpha))


def cmd_feed(args):
    """Feed the amoeba a number to factor. The organism's own factoring
    task IS the feeding: N is ingested as its source word (a belt of
    glyph pellets), each operation in the receipt is one bite — a
    candidate-factor morsel (its Belnap bit word) carried from the belt to
    the acting tip, non-factors spat out (eliminated) — and
    result.exact_product is the swallow."""
    if args.number and args.number.bit_length() < 128:
        sys.exit('N is %d bits; the factoring task needs an odd N of at '
                 'least 128 bits' % args.number.bit_length())
    ts = shutil.get_terminal_size((100, 34))
    cols = min(args.width, ts.columns)
    W = max(16, cols)
    Hbelt = max(12, 2 * (ts.lines - 5))
    H = Hbelt + 4
    sys.stdout.write(ALT_ON + HIDE)
    runner = None
    try:
        screen = Screen()
        path = Path(args.file) if args.file else None
        if args.number and path is None:
            prior = newest_return()
            runner = subprocess.Popen(
                [sys.executable, str(HERE / 'cli.py'), 'factor',
                 str(args.number), '--seconds', str(args.seconds)],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                start_new_session=True)
            # The screen is up immediately. What is shown is the meal itself:
            # N's decimal digits as the pellet belt, the prepared factor
            # circuit's own source stream as a ticker band, and the live
            # phase of the native run. The receipt animates when it lands.
            import random
            rng = random.Random(args.number % (1 << 64))
            sea = [rng.choice([0] * 24 + [1, 2, 4, 8, 3, 5, 10])
                   for _ in range(W * H)]
            food = str(args.number)
            belt = [T_PELLET if ch == 'T' else F_PELLET if ch == 'F'
                    else (200, 200, 210) for ch in food]
            digest = 0
            refused = None
            newdir = None
            circuit_src = ''
            while path is None:
                # follow the live run: phase, prepared circuit artifacts
                if newdir is None and digest % 3 == 0:
                    dirs = [p for p in RUNS.iterdir() if p.is_dir()]
                    if dirs:
                        cand = max(dirs, key=lambda p: p.stat().st_mtime)
                        if prior is None or cand != prior.parent:
                            newdir = cand
                phase, circuit_note = 'preparing circuit', ''
                if newdir is not None:
                    src = newdir / 'prepared' / 'source.imasm'
                    circ = newdir / 'prepared' / 'circuit.bin'
                    if src.exists():
                        text = src.read_text(errors='replace')
                        if not circuit_src:
                            circuit_src = ''.join(
                                ch for ch in text if not ch.isspace())
                        kb = circ.stat().st_size // 1024 if circ.exists() else 0
                        circuit_note = '  circuit %dKB' % kb
                    try:
                        active = json.loads((newdir / 'active.json').read_text())
                        phase = active.get('phase') or active.get('status', phase)
                    except (OSError, ValueError):
                        pass
                sea = step_conway(sea, W, H)
                fr = Frame(W, H)
                draw_evolve(fr, sea, [0] * (W * H), W, H,
                            (W // 2, Hbelt // 2), [], [], digest)
                # the circuit's own source stream, scrolling one dot-row
                if circuit_src:
                    band = circuit_src[digest % len(circuit_src):]
                    band = band + circuit_src[:digest % len(circuit_src)]
                    band = band[:W]
                    y = Hbelt // 2
                    for x, ch in enumerate(band):
                        if ch.isalnum() or ord(ch) > 127:
                            fr.pixel(x, y, QCOL[(1 << (ord(ch) % 4))] if ord(ch) % 4 != 3
                                     else QCOL[8])
                # the food itself: N's digits as the pellet belt
                draw_belt(fr, belt, W, H, eaten=0, alpha=0.9)
                word = food if len(food) <= 60 else food[:26] + '...' + food[-26:]
                line = ('amoeba  digesting %d-bit N  %s  %ds  %s%s  '
                        '(0s = no limit)'
                        % (args.number.bit_length(), phase,
                           int(digest / max(args.fps, 0.1)), word, circuit_note))
                sys.stdout.write(screen.draw(fr, line) + '\n')
                sys.stdout.flush()
                digest += 1
                if args.fps > 0:
                    time.sleep(1.0 / args.fps)
                if digest % 3:
                    continue
                cand = newest_return()
                if cand and cand != prior and cand.exists():
                    path = cand
                    break
                if runner.poll() is not None:
                    deadline = time.time() + 5
                    while time.time() < deadline and path is None:
                        cand = newest_return()
                        if cand and cand != prior and cand.exists():
                            path = cand
                        time.sleep(0.2)
                    if path is None:
                        dirs = [p for p in RUNS.iterdir() if p.is_dir()]
                        rec = None
                        if dirs:
                            newest = max(dirs, key=lambda p: p.stat().st_mtime)
                            if (newest / 'receipt.json').exists():
                                rec = json.loads((newest / 'receipt.json').read_text())
                        note = ''
                        if runner.stdout:
                            note = runner.stdout.read().decode(errors='replace')[-200:].strip()
                        refused = (note if note else None) \
                            or (rec.get('error') if rec else None) \
                            or (rec.get('verification_error') if rec else None) \
                            or ('timed out' if rec and rec.get('timeout') else None) \
                            or 'runner exited without a receipt'
                    break
            if refused:
                sys.exit('meal refused: %s' % refused)
        if path is None or not path.exists():
            sys.exit('no return.json found')
        data = json.loads(path.read_text())
        task = data.get('task')
        if not task:
            sys.exit('this run carries no factoring task; feed a number with: '
                     'organism pixels feed <odd 128-bit N>')
        ops = task.get('operations', [])
        result = task.get('result') or {}
        nodes = data['nodes']
        pos = colony_positions(nodes, W, Hbelt)
        by_id = {n['id']: n for n in nodes}
        grid = [0] * (W * H)
        body = [0] * (W * H)
        ripples = []
        gen = 0
        belt = []
        for ch in str(task.get('source_word', '')):
            belt.append(T_PELLET if ch == 'T' else F_PELLET if ch == 'F'
                        else (200, 200, 210))
        revealed = 0
        for i, act in enumerate(data['actions']):
            tip_pos = pos.get(act['tip'], (W // 2, Hbelt // 2))
            while revealed < min(i + 2, len(nodes)):
                nid = revealed
                revealed += 1
                p = pos.get(nid)
                if p:
                    grid[p[1] * W + p[0]] |= by_id[nid]['state'] or by_id[nid]['boundary']
                    body[p[1] * W + p[0]] = 1
            op = ops[i] if i < len(ops) else None
            morsel = []
            if op is not None:
                fac = [f for f in op['learning_context']['fields']
                       if f['name'] == 'factor'][0]['word']
                morsel = [T_PELLET if c == 'T' else F_PELLET for c in fac['cells']]
            K = max(1, args.per_action)
            for f in range(K):
                t = (f + 1) / K
                fr = Frame(W, H)
                draw_evolve(fr, grid, body, W, H, tip_pos, [], ripples, gen)
                # the morsel travels from the belt to the acting tip
                mx = int(tip_pos[0] * t + W / 2 * (1 - t))
                my = int(tip_pos[1] * t + (H - 3) * (1 - t))
                x0 = mx - len(morsel) // 2
                for k, col in enumerate(morsel):
                    fr.pixel(min(max(x0 + k, 0), W - 1), my, col)
                if op is not None:
                    draw_belt(fr, belt, W, H,
                              eaten=int(t * (i + 1) / max(1, len(data['actions'])) * len(belt)),
                              alpha=1.0)
                    ex = W // 2 + (i % 2) * 4 - 2
                    fr.pixel(ex, H - 1, scale(F_PELLET, 1.0 - t))
                line = ('feed %s  bite %d/%d  m %s -> %s  elim %s  cursor %s'
                        % (args.number or path.parent.name, i + 1, len(data['actions']),
                           op['before_factor'] if op else '-',
                           op['factor'] if op else '-',
                           op['eliminated'] if op else '-',
                           task.get('factor_cursor', '-')))
                sys.stdout.write(screen.draw(fr, line) + '\n')
                sys.stdout.flush()
                grid = step_hybrid(grid, W, H, body)
                gen += 1
                ripples = [(c, a + 1) for c, a in ripples if a < 5]
                if args.fps > 0:
                    time.sleep(1.0 / args.fps)
            if op is not None and op['eliminated']:
                ripples.append((tip_pos, 0))
        # the swallow: exact product collapses the belt into the body
        for f in range(6):
            fr = Frame(W, H)
            draw_evolve(fr, grid, body, W, H, (W // 2, Hbelt // 2), [], ripples, gen)
            if result.get('exact_product'):
                draw_belt(fr, belt, W, H, eaten=int((f + 1) / 6 * len(belt)), alpha=1.0)
                ripples.append(((W // 2, Hbelt // 2), f // 2))
            sys.stdout.write(screen.draw(fr,
                             ('swallow  exact product' if result.get('exact_product')
                              else 'budget exhausted at cursor %s — still hungry'
                                   % task.get('factor_cursor', '?'))) + '\n')
            sys.stdout.flush()
            if args.fps > 0:
                time.sleep(1.0 / args.fps)
        if result.get('exact_product'):
            print('N = %s x %s  (exact)' % (result.get('p'), result.get('q')))
        else:
            print('remainder: %s' % result.get('remainder'))
    except KeyboardInterrupt:
        pass
    finally:
        if runner is not None and runner.poll() is None:
            try:
                os.killpg(os.getpgid(runner.pid), signal.SIGTERM)
            except OSError:
                runner.terminate()
            if newdir is not None:
                try:
                    pid = json.loads((newdir / 'active.json').read_text()).get('pid')
                    if pid:
                        os.kill(pid, signal.SIGTERM)
                except (OSError, ValueError):
                    pass
        sys.stdout.write(SHOW + ALT_OFF + RESET)
        sys.stdout.flush()


def cmd_nlife(args):
    """Replay a native organism LIFE run. The kernel executes the synchronous
    SIXTEEN_3 generations; every action's task_operations snapshot is one
    computed board, so the viewer only paints what the organism itself ran."""
    path = Path(args.file) if args.file else newest_return()
    if not path or not path.exists():
        sys.exit('no return.json found; run organism life first')
    data = json.loads(path.read_text())
    task = data.get('task') or {}
    if task.get('schema') != 'sixteen3-life-v1':
        sys.exit('this run carries no sixteen3-life task')
    boards = []
    for act in data.get('actions', []):
        for op in act.get('task_operations', []):
            st = op.get('state')
            if st is None:
                st = op.get('retained_state')
            if isinstance(st, str) and 'sixteen3-life' in st:
                try:
                    st = json.loads(st)
                except ValueError:
                    continue
            if isinstance(st, dict) and st.get('schema') == 'sixteen3-life-v1':
                boards.append(st)
    if not boards:
        boards = [task]
    ts = shutil.get_terminal_size((100, 34))
    cols = min(args.width, ts.columns)
    W, H = boards[0]['width'], boards[0]['height']
    k = max(1, min(cols // max(W, 1), (ts.lines - 3) // max(H, 1), 4))
    FW, FH = 2 * k * W, 2 * k * H
    sys.stdout.write(ALT_ON + HIDE)
    screen = Screen()
    try:
        for snap in boards:
            fr = Frame(FW, FH)
            draw_life(fr, snap['cells'], W, H, k)
            b, d = snap.get('births', [0] * 4), snap.get('deaths', [0] * 4)
            line = ('native LIFE  run %s  gen %d/%s  %s  births N%d T%d F%d B%d  '
                    'deaths N%d T%d F%d B%d'
                    % (path.parent.name, snap.get('generation', 0),
                       snap.get('generation_limit', '?'),
                       snap.get('boundary', '?'),
                       b[0], b[1], b[2], b[3], d[0], d[1], d[2], d[3]))
            sys.stdout.write(screen.draw(fr, line) + '\n')
            sys.stdout.flush()
            if args.fps > 0:
                time.sleep(1.0 / args.fps)
        final = boards[-1]
        p = populations(final['cells'])
        fr = Frame(FW, FH)
        draw_life(fr, final['cells'], W, H, k)
        sys.stdout.write(screen.draw(
            fr, 'native LIFE  final  gen %s  pops N:%d T:%d F:%d B:%d'
            % (final.get('generation', '?'), p[0], p[1], p[2], p[3])) + '\n')
        sys.stdout.flush()
        if args.fps > 0:
            time.sleep(2.0)
    except KeyboardInterrupt:
        pass
    finally:
        sys.stdout.write(SHOW + ALT_OFF + RESET)
        sys.stdout.flush()


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='mode')
    for name, fn in [('replay', cmd_replay), ('live', cmd_live), ('grow', cmd_grow)]:
        s = sub.add_parser(name)
        s.add_argument('file', nargs='?', help='return.json (replay only)')
        s.add_argument('--fps', type=float, default=4.0)
        s.add_argument('--width', type=int, default=100)
        s.add_argument('--once', action='store_true', help='render the final frame only')
        s.add_argument('--loop', action='store_true')
        s.add_argument('--detail', action='store_true', help='instrument panel instead of colony')
        if name == 'grow':
            s.add_argument('--steps', type=int, default=8)
            s.add_argument('--mask', type=int, default=8)
        s.set_defaults(fn=fn, detail=False, once=False, loop=False)
    s = sub.add_parser('evolve', help='watch the amoeba: the organism crawling, eating, evolving')
    s.add_argument('file', nargs='?', help='return.json; defaults to latest run')
    s.add_argument('--per-action', type=int, default=2, help='CA generations per action')
    s.add_argument('--sea-gliders', type=int, default=8, help='gliders seeded in the sea')
    s.add_argument('--grow', type=int, default=0, help='run cli.py grow --steps N when the replay ends, then continue')
    s.add_argument('--mask', type=int, default=8)
    s.add_argument('--fps', type=float, default=6.0)
    s.add_argument('--width', type=int, default=100)
    s.set_defaults(fn=cmd_evolve)
    s = sub.add_parser('feed', help='feed the amoeba a number to factor')
    s.add_argument('number', nargs='?', type=int, help='odd N (>= 128 bits) to factor')
    s.add_argument('--file', help='animate an existing factor run receipt instead')
    s.add_argument('--seconds', type=int, default=0,
                   help='native execution budget; 0 = no limit, run to closure')
    s.add_argument('--per-action', type=int, default=4, help='frames per bite')
    s.add_argument('--fps', type=float, default=6.0)
    s.add_argument('--width', type=int, default=100)
    s.set_defaults(fn=cmd_feed)
    s = sub.add_parser('life', help='run SIXTEEN_3-Life (monotone bootstrap or Conway lift)')
    s.add_argument('--rule', choices=['monotone', 'conway'], default='monotone')
    s.add_argument('--seed', choices=['bcluster', 'phases', 'upgrade', 'glider', 'random', 'organism'],
                   default='bcluster')
    s.add_argument('--file', help='return.json to seed from (--seed organism)')
    s.add_argument('--steps', type=int, default=0, help='generations; 0 = until LFP/bound')
    s.add_argument('--fps', type=float, default=8.0)
    s.add_argument('--width', type=int, default=100)
    s.add_argument('--selftest', action='store_true')
    s.set_defaults(fn=cmd_life)
    s = sub.add_parser('nlife', help='replay a native organism LIFE run (sixteen3-life-v1)')
    s.add_argument('file', nargs='?', help='return.json; defaults to latest run')
    s.add_argument('--fps', type=float, default=4.0)
    s.add_argument('--width', type=int, default=100)
    s.add_argument('--once', action='store_true', help='render the final frame only')
    s.set_defaults(fn=cmd_nlife)
    args = p.parse_args(argv)
    (args.fn or cmd_replay)(args)


if __name__ == '__main__':
    main()
