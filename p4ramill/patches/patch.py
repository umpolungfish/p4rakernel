from pathlib import Path

candidates = [
    Path("/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/Imscribing/PlasmaNumberProtocol.lean"),
    Path("Imscribing/PlasmaNumberProtocol.lean"),
]
path = next((p for p in candidates if p.exists()), None)
if path is None:
    raise FileNotFoundError("Could not locate Imscribing/PlasmaNumberProtocol.lean")

src = path.read_text(encoding="utf-8")

old = """  cases h2 : adelicState16 n x 2 <;>
    cases h3 : adelicState16 n x 3
  · rw [h2, h3] at hpar; cases hpar
  · rw [h2, h3]; rfl
  · rw [h2, h3]; rfl
  · rw [h2, h3]; rfl"""

new = """  cases h2 : adelicState16 n x 2 <;>
    cases h3 : adelicState16 n x 3
  · rw [h2, h3] at hpar; cases hpar
  · rfl
  · rfl
  · rfl"""

count = src.count(old)
if count != 1:
    raise ValueError(f"Expected 1 match, found {count}")

path.write_text(src.replace(old, new, 1), encoding="utf-8")
print(f"Patched adelic_trilatticeTier_O_inf in {path}")