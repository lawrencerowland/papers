"""Replay the two sessions on intentionally altered, disposable copies."""
from pathlib import Path
from shutil import copytree
import os, re, subprocess, tempfile

cases = [
 ("Prefix_Bound","max 0 (r s - d + overrun","max 0 (r s + d + overrun","reverse the prefix allowance"),
 ("Reflection","if a = hold then reject s else 0","if a = hold then 0 else 0","drop rejected probability"),
 ("Rail_Steps","(t-1) a then t-1 else t","(t-1) a then t else t","suppress a backward step"),
 ("Ticket_Toggle",r"b(m:= \<not>b m)",r"b(m:= b m)","make the sign switch ineffective"),
 ("Comb","if b then even j else even t","if b then even j else True","use a constant wire colour"),
 ("Height_Tags","if a then 26 else 0","if a then 13 else 0","merge the two tag offsets"),
 ("Cubic_Growth",r"generators = small_shifts \<union> moves lattice_move","generators = moves lattice_move","remove the translation generators"),
 ("Plain_Statement",r"(\<forall>K. finite K \<longrightarrow> mu {F. finite F \<and> K\<subseteq>F} = 1)", "True","omit the full-weight cone requirement"),
]
boards = [
 ("Route_Copies","spare_site x Ax=2*fst x+1","spare_site x Ax=2*fst x","superimpose the main and spare layers"),
 ("Code_Grid","if snd p i then 1 else -1","if snd p i then 1 else 1","lose the reverse face step"),
 ("Code_Switch",r"wall (next_ax i) \<circ> wall i \<circ> probe i r",r"wall i \<circ> wall i \<circ> probe i r","cancel the complementary flip"),
 ("Regular_Transport","(if q then 1 else 0) - r i","(if q then 0 else 0) - r i","drop the external reflection offset"),
]
root = Path(__file__).resolve().parent
def run():
    for i,(theory,old,new,description) in enumerate(cases+boards,1):
        core = i<=len(cases)
        with tempfile.TemporaryDirectory() as base:
            dst=copytree(root/("Cubic" if core else "Six"),Path(base)/"trial")
            name="Grid_Negative_"+str(i)
            rt=dst/"ROOT"
            rt.write_text(rt.read_text().replace("Cubic_Samples" if core else "Six_Colours",name))
            f=dst/(theory+".thy")
            s=f.read_text()
            if s.count(old)!=1: raise RuntimeError("Patch count for "+theory)
            f.write_text(s.replace(old,new))
            result=subprocess.run([os.environ.get("ISABELLE","isabelle"),"build","-j1","-o","threads=2","-o","parallel_proofs=0",*([] if core else ["-d",str(root/"Cubic")]),"-D",str(dst)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            log=result.stdout.replace(str(dst),"<trial>")
            loc=re.search(r'At command "([^"]+)" \(line (\d+) of "[^"]*/([A-Za-z_]+)\.thy"\)',log)
            if (not result.returncode or not loc or loc[3]!={"Ticket_Toggle":"Rail_Permutations"}.get(theory,theory) or
                not re.search(r'Failed to (?:apply|finish)|Failed to refine|proof method|Failed to solve|No subgoals|no unifiers|Failed to show',log)
                or re.search(r'Bad theory|Undefined fact|syntax error|Out of memory|Timeout|Type unification failed',log)):
                raise RuntimeError(f"Unexpected control outcome, inspect manually in {theory}\n{log}")
            print(f"{i}  {theory} → {loc[3]} line {loc[2]}  rejected at {loc[1]}  | {description}",flush=True)
if __name__=="__main__":
    run()
