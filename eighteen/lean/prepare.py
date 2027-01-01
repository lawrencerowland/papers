from witness import lower
from pathlib import Path

S, tx, Q, V = lower()
R = []
for (z, o), q, row in zip(tx, Q, V):
    if any(n not in range(1<<24) for n in row):
        raise ValueError("out of range")
    u = sum(n << (24*(3*a+t)) for (a,t),n in zip(S,row))
    R.append(f"(.leaf ⟨{z},{o},{3000000+q},{3000000-3*q},{u}⟩)")
def tree(xs):
    if len(xs) == 1:
        return xs[0]
    return "(.branch\n" + tree(xs[::2]) + "\n" + tree(xs[1::2]) + ")"

P = Path("src")
P.joinpath("Stakes.lean").write_text(
    "import LowerCheck\nnamespace Eighteen.Lower\n\ndef data : Tree :=\n" +
    tree(R) + "\n\ndef schedule := lookup data\n\nend Eighteen.Lower\n")

def combine(s):
    if len(s)==1: return s[0]
    mid=len(s)//2
    return "(append " + combine(s[:mid]) + " " + combine(s[mid:]) + ")"

N = len(tx)
mods = []
heads = []
for start in range(0, N, 320):
    end = min(N, start + 320)
    stem = "Costs"+str(start)
    mods.append(stem)
    s = "import Stakes\nimport Intervals\n\nnamespace Eighteen.Lower\n\n"
    s += "set_option maxRecDepth 4000\nset_option maxHeartbeats 6000000\n\n"
    parts = []
    for a in range(start, end, 32):
        b = min(end,a+32)
        parts.append("row"+str(a))
        s += f"theorem {parts[-1]} : Pass schedule {N} {a} {b} :=\n  block {a} {b} (Eq.refl true)\n\n"
    heads.append("batch"+str(start))
    s += f"theorem {heads[-1]} : Pass schedule {N} {start} {end} :=\n  {combine(parts)}\n\nend Eighteen.Lower\n"
    P.joinpath(stem+".lean").write_text(s)

s = ''.join(f"import {k}\n" for k in mods)
s += f"""
namespace Eighteen.Lower

theorem passed : Table schedule {N} :=
  fun h => {combine(heads)} h (Nat.zero_le h)

end Eighteen.Lower
"""
P.joinpath("Checked17.lean").write_text(s)

from witness import upper
S, turns, R, edges, d = upper()

def search(xs):
    if len(xs) == 1:
        return "(.one "+str(xs[0])+")"
    return "(.split\n"+search(xs[::2])+"\n"+search(xs[1::2])+")"

sources=[]
for h,record in enumerate(edges):
    for s,mass in enumerate(R[h]):
        data = [mass]
        for x,z in [(0,0),(0,1),(1,0)]:
            cells = [0]*40
            for i,a,b,j,n in record:
                if (s,x,z) == (i,a,b):
                    cells[j] += n
            if any(n not in range(1<<24) for n in cells):
                raise ValueError("bad flow")
            data.append(sum(n << (24*j) for j,n in enumerate(cells)))
        sources.append("⟨"+",".join(map(str,data))+"⟩")

s = f"""import UpperCheck

namespace Eighteen.Upper

def weights : Lookup Nat :=
{search(d)}

def turns : Lookup (Nat × Nat) :=
{search(turns)}

def clocks : Lookup Clock :=
{search(["⟨"+str(a)+","+str(t)+"⟩" for a,t in S])}

def sources : Lookup Source :=
{search(sources)}

def device : Plan where
  start := get weights
  turn := fun h x => if x then (get turns h).2 else (get turns h).1
  state := get clocks
  r := fun h s => (get sources (40*h+s)).size
  edge := fun h s => routes (get sources (40*h+s))

end Eighteen.Upper
"""
P.joinpath("Machine.lean").write_text(s)

s = "import Machine\n\nnamespace Eighteen.Upper\n\n"
s += "set_option maxRecDepth 4000\nset_option maxHeartbeats 10000000\n\n"
for h in range(7):
    s += f"theorem record{h} : testRecord device {h} = true := Eq.refl true\n\n"
s += "theorem complete : Done device := by\n  refine ⟨rfl,?_⟩\n  intro h l\n"
s += "  have k : "+" ∨ ".join("h = "+str(h) for h in range(7))+" := by omega\n"
s += "  rcases k with "+"|".join("rfl" for _ in range(7))+"\n"
for h in range(7):
    s += f"  · exact record{h}\n"
s += "\nend Eighteen.Upper\n"
P.joinpath("Checked18.lean").write_text(s)
