"""Replay Two failures of Martin’s Axiom under countable choice. Requires Python 3 and Isabelle2025-2."""
import argparse
from collections import Counter
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
AUDIT = "Tree_Audit"
THM = r"^(?:lemma|theorem|corollary) (\w+)(?: \[simp\])?:"
DEFS = r"^definition (\w+) "
# Each pair of strings occurs inside the specified theorem only.
CONTROLS = {
    "no-fresh-children": ("Dense_Tree", "dense_tree_obstruction", '"fresh_pair(T,J)"', '"0=0"'),
    "no-countable-choice": ("Dense_Tree", "dense_tree_obstruction", '"indexed_choice(nat)"', '"0=0"'),
    "no-supports": ("Dense_Tree", "dense_tree_obstruction", '"tree_supports(T,r,J)"', '"0=0"'),
    "same-answer": ("Same_Requests", "same_requests_separate", r"\<not>(\<exists>G.", r"(\<exists>G."),
    "bounded-height": ("Filter_Colour", "filter_splits", '"meets_heights(F,r,d)"', '"F=F"'),
    "no-directedness": ("Filter_Colour", "filter_splits", '"directed_in(records(T,r,d,J),F)"',
                        r'"F\<subseteq>records(T,r,d,J)"'),
    "reversed-colouring": ("Colour_Filter", "height_filter_iff", r"\<longleftrightarrow> (\<exists>W.",
                           r"\<longleftrightarrow> \<not>(\<exists>W."),
    "no-operation": ("No_Merging", "filter_with_merger", '"merger(P,B)"', '"P=P"'),
    "allow-operation": ("No_Merging", "no_merger", r'shows "\<not>merger(', 'shows "merger('),
    "no-fresh-columns": ("Spare_Columns", "spare_overlap", r'"f\<in>inj(U,J-U)"', r'"f\<in>inj(U,J)"'),
    "overlapping-supports": ("Branchless_Union", "shared_base_union", r"F\<inter>G\<subseteq>E",
                            r"F\<inter>G\<subseteq>T"),
    "no-indexed-choice": ("Count_New_Stages", "short_changes", '"indexed_choice(U)"', '"U=U"'),
    "no-antichain-bound": ("Count_New_Stages", "short_changes", '"no_long_antichain(U,P,M)"', '"P=P"'),
    "unmoved-sample": ("Moved_Samples", "move_replies", r"w\<in>S \<and> avoids_base(w,L,D)",
                      r"w\<in>S \<and> w=w"),
    "graph-no-twins": ("No_Linked_Family", "boolean_obstruction", '"exterior_twins(X,R)"', '"R=R"'),
    "graph-no-trace": ("No_Linked_Family", "boolean_obstruction", '"trace_graph(X,R)"',
                       r'"undirected(R) \<and> flexible(X,R)"'),
    "linked-hits-all": ("No_Linked_Family", "linked_misses",
                        r"\<exists>n\<in>nat. F\<inter>large_regions(X,R,n)=0",
                        r"\<forall>n\<in>nat. F\<inter>large_regions(X,R,n)\<noteq>0"),
    "allow-cross-edges": ("Clique_Supports", "joint_clique_support", "no_cross(R,F-E,G-E)", "F=F"),
    "window-cross-edges": ("Clique_Windows", "exclude_both", "no_cross(R,H-E,G-E)", "H=H"),
    "no-cover-transport": ("Compact_Cliques", "two_windows",
                           '"transported_cover(X,cliques(X,R),R,E,C)"', '"E=E"'),
    "reverse-compactness": ("Compact_Cliques", "clique_compact",
                            'shows "finite_cover(C,cliques(X,R))"', r'shows "\<not>finite_cover(C,cliques(X,R))"'),
    "no-prescription": ("Clique_Space", "size_dense_open", '"flexible(X,R)"', '"X=X"'),
    "no-finite-consistency": ("Centred_Completion", "generate_filter", '"centred_in(P,r,C)"',
                              r'"C\<subseteq>P"'),
    "reversed-completion": ("Centred_Completion", "centred_iff_images", r"(\<exists>F. positive_filter(",
                            r"\<not>(\<exists>F. positive_filter("),
    "overwrite-fixed-part": ("Actual_Placement", "place_pattern", r'"base_part(E,p)\<subseteq>q"', '"q=q"'),
    "no-ground-test": ("Actual_Placement", "actual_placement",
                       r'"placements(P,p,E,r,T)\<union>avoidance(P,base_part(E,p))\<in>K"', '"p=p"'),
    "allow-outside-condition": ("Actual_Placement", "actual_placement", r'"p\<in>G"', '"p=p"'),
    "no-graph-replication": ("Copy_Consequences", "graph_consequences", '"copy_law(X,R)"', '"X=X"'),
    "unequal-traces": ("Copy_Trace", "equal_trace_hits", r'"p\<inter>E=q\<inter>E"', '"p=p"'),
    "no-edge-test": ("Copy_Trace", "equal_trace_hits", '"spans(R,p-E,B-E)"', '"B=B"'),
    "unbounded-stages": ("Counting_Changes", "bounded_subset", '"inj(csucc(K),S)=0"', '"S=S"'),
    "missing-inner-lists": ("Orbit_Families", "two_lists_suffice", '"orbit_lists(P,D,M)"', '"D=D"'),
    "overlap-colours": ("Two_Colours", "diagonal_collapse", r'"R\<inter>S=0"', '"R=R"'),
    "unlinked-rectangles": ("Two_Colours", "diagonal_collapse",
                            r'"boxes_linked(rows(X,R)\<times>rows(X,S),G)"',
                            r'"G\<subseteq>rows(X,R)\<times>rows(X,S)"'),
    "nonvertex": ("Two_Colours", "dense_diagonal", r'"x\<in>X"', '"x=x"'),
    "missing-codes": ("Two_Colours", "old_codes", r'"h\<in>surj(X,A)"', r'"h\<in>X->A"'),
    "no-common-trace": ("One_Vertex", "decide_together",
        "bridges(cliques(X,R),clique_order(X,R),D(i),E)", "i=i"),
    "no-label-agreement": ("One_Vertex", "decide_together", "f(i,t)=f(i,v)", "t=t"),
    "no-double-edges": ("Tagged_Vertices", "tag_dense", "double_edges(X,R,S,t,h,A)", "X=X"),
    "no-tag-restriction": ("Tagged_Vertices", "old_cardinal", r"\<Longrightarrow> x=y", r"\<Longrightarrow> x=x"),
    "unmet-codes": ("Tagged_Vertices", "old_cardinal", r"G\<inter>tag_request(X,R,S,h,a)\<noteq>0", "a=a"),
}
PROBES = ("proof-gap", "new-axiom", "new-ancestor")


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def inventory():
    sources = {f.stem: f.read_text(encoding="utf-8") for f in sorted(ROOT.glob("*.thy"))}
    audit = sources.pop(AUDIT)
    results, definitions = [], []
    for name, body in sources.items():
        require("\r" not in body and body.endswith("\n"), name + " newlines")
        require(re.search(r"^theory " + name + r" imports", body, re.M), name + " header")
        for pattern in [r"\b(?:sorry|oops|axiomatization|axioms)\b", r"^\s*(?:ML|setup|method_setup)\b"]:
            require(not re.search(pattern, body, re.M), name + " unexpected source command")
        results.extend(name + "." + n for n in re.findall(THM, body, re.M))
        definitions.extend(name + "." + n + "_def_raw" for n in re.findall(DEFS, body, re.M))
    thms = audit.split("@{thms", 1)[1].split("}", 1)[0].split()
    defs = re.findall(r'"(\w+\.\w+_def_raw)"', audit)
    require(Counter(thms) == Counter(results) and len(results) == len(set(results)), "theorem inventory")
    require(Counter(defs) == Counter(definitions) and len(defs) == len(set(defs)), "definition inventory")
    for name, spec in CONTROLS.items():
        mutate(sources[spec[0]], *spec)
    print(f"Inventory: {len(sources)} mathematical theories, one audit, {len(results)} named results, "
          f"{len(definitions)} definitions. Inventory alone checks no proof.", flush=True)


def mutate(body, theory, theorem, before, after):
    header = re.search(r"^(?:theorem|lemma|corollary) " + theorem + ":", body, re.M)
    require(header, theory + "." + theorem)
    first = header.start()
    after_header = body[header.end():]
    end = re.search(r"^(?:theorem|lemma|corollary|definition|end)\b", after_header, re.M)
    require(end, "missing next command")
    last = header.end() + end.start()
    scope = body[first:last]
    require(scope.split("\nproof", 1)[0].count(before) == 1 and before != after, "wrong alteration " + theorem + " " + before)
    # End this test theory immediately after the target proof. A failed
    # application downstream would be a much weaker diagnostic.
    data = body[:first] + scope.replace(before, after, 1) + "\nend\n"
    return data, (1 + body[:first].count("\n"), body[:last].count("\n"))


def build(path):
    cmd = ["isabelle", "build", "-c", "-j", "1", "-o", "threads=3", "-o", "timeout=180", "-D", str(path)]
    run = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
    out = run.stdout + run.stderr
    for bad in ("*** Timeout", "Consumer thread failure", "Outer syntax error", "Inner syntax error",
                "Malformed command", "Undefined fact", "Undefined constant", "Failed to load theory"):
        require(bad not in out, "Invalid test run\n" + out[-2400:])
    return run.returncode, out


def check(name):
    with TemporaryDirectory(prefix="filter-zf-") as work:
        root = Path(work) / "Check"
        root.mkdir()
        for f in ROOT.glob("*.thy"):
            shutil.copy2(f, root / f.name)
        key = "Filter_" + name.replace("-", "_")
        quick = "true" if name == "proof-gap" else "false"
        target = CONTROLS[name][0] if name in CONTROLS else AUDIT
        (root / "ROOT").write_text(f"session {key} = ZF +\n"
            f"  options [document = false, quick_and_dirty = {quick}]\n  theories {target}\n", encoding="utf-8")
        if name in CONTROLS:
            th, theorem, old, new = CONTROLS[name]
            f = root / (th + ".thy")
            changed, lines = mutate(f.read_text(encoding="utf-8"), th, theorem, old, new)
            f.write_text(changed, encoding="utf-8")
            reason = (r"Failed to (?:apply|finish|refine|show|match)|OF: no unifiers|"
                      r"Failed to solve|Proof failed|Failed to prove|Failed to refine")
        elif name == "proof-gap":
            f = root / "Same_Requests.thy"
            start, tail = f.read_text(encoding="utf-8").split("theorem same_requests_separate:", 1)
            stat = tail.split("\nproof", 1)[0]
            require(len(stat) < len(tail), "proof boundary")
            f.write_text(start + "theorem same_requests_separate:" + stat + "\nsorry\n\nend\n", encoding="utf-8")
            reason = "A theorem has an unclosed hypothesis or uses a proof oracle"
        elif name == "new-axiom":
            f = root / "Same_Requests.thy"
            f.write_text(f.read_text(encoding="utf-8").replace("\nbegin\n",
                '\nbegin\n\naxiomatization where unrequested_equation: "0=0"\n', 1), encoding="utf-8")
            reason = "Unexpected axioms beyond ZF"
        elif name == "new-ancestor":
            (root / "Additional.thy").write_text("theory Additional imports ZF\nbegin\nend\n", encoding="utf-8")
            f = root / "Tree_Audit.thy"
            f.write_text(f.read_text(encoding="utf-8").replace("imports Same_Requests", "imports Additional Same_Requests", 1),
                         encoding="utf-8")
            reason = "Unexpected theories beyond ZF"
        else:
            raise ValueError(name)
        rc, out = build(root)
        require(rc and re.search(reason, out), f"Unexpected response to {name}\n" + out[-3500:])
        if name in CONTROLS:
            locations = re.findall(r'line (\d+) of "[^"\n]*/Check/' + th + r'\.thy"', out)
            require(any(lines[0] <= int(k) <= lines[1] for k in locations),
                    f"Wrong location for {name}\n" + out[-3500:])
            where = min(int(k) for k in locations if lines[0] <= int(k) <= lines[1])
            print(f"Rejected {name} in {th}.{theorem} at line {where}", flush=True)
        else:
            require("Tree_Audit.thy" in out, out[-2200:])
            print(f"Audit rejected {name}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="Only inspect the source inventory")
    parser.add_argument("--controls", action="store_true", help="After the clean build run all negative controls")
    parser.add_argument("--one", choices=[*CONTROLS, *PROBES], help="Run a single negative control")
    args = parser.parse_args()
    inventory()
    if args.one:
        check(args.one)
    elif not args.inventory:
        code, result = build(ROOT)
        require(code == 0, result)
        print(result.strip(), flush=True)
        print("Clean Filter_ZF session including Tree_Audit passed.", flush=True)
        if args.controls:
            for n in (*PROBES, *reversed(CONTROLS)):
                check(n)
            print(f"Rejected {len(CONTROLS)} mathematical alterations and {len(PROBES)} audit probes.")
