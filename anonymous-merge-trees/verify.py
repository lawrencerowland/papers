"""Re-run every check. Outputs are printed, and no source files are modified."""
from pathlib import Path
from subprocess import run
import sys
if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled")
parent=Path(__file__).resolve().parent
for name in ("crossings","switches","enumeration","multiplicities","calibration","cantor","transfer","pdf"):
    print("\n---", name, "---", flush=True)
    run([sys.executable,"-B",str(parent/"checks"/(name+".py"))],cwd=parent,check=True)
print("\nAll finite tests passed.")
