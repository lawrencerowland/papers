#!/usr/bin/env python3
"""Replay the two Isabelle sessions. Optionally test mutations in fresh directories."""
import argparse
import csv
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ISABELLE = os.environ.get("ISABELLE", "isabelle")
TESTS = [
    ["Cohen_Grid","square_cannot_fit","< card A * card B","\\<le> card A * card B"],
    ["Column_Actions","enlarge_action","Suc k < h","Suc k \\<le> h"],
    ["Large_Fixed_Group","fixed_on_many_letters","L v \\<noteq> 0","L v = 0"],
    ["Marked_Vertices","last_mark","step m x\\<noteq>x","step m x=x"],
    ["Orbit_Bounds","small_orbit","\\<le> (\\<Prod>","< (\\<Prod>"],
    ["Small_Base","half_base","2 * card D","3 * card D"],
    ["Threshold_Scores","matrix_bound","shows \"M^2 \\<le>","shows \"M^2 <"],
    ["Young_Sums","identity_coefficient","id = 1","id = 0"],
    ["Retaining_Directions","safe_refinements","f 0 \\<noteq> 0","f 0 = 0"],
    ["Compatible_Images","compatible_extension","l x = h \\<Longrightarrow> f x = x","l x = h \\<Longrightarrow> f x \\<noteq> x"],
    ["Common_Refinement","common_refinement","negligible (d i)","negligible (\\<lambda>n. 0)"],
    ["ZF_Choice","bounded_width_choice","f\\<in>Pi(nat,X)","f\\<in>Pi(succ(nat),X)"],
    ["ZF_Label_Order","no_filter","meets_directed(F,steps,requests)","\\<not>meets_directed(F,steps,requests)"],
    ["ZF_Multiple","ma_failure_implies_multiple","\\<not>(\\<exists>f. f\\<in>Pi(nat,B))","(\\<exists>f. f\\<in>Pi(nat,B))"],
    ["ZF_Omitted","orbit_disjoint","p\\<noteq>q","p=q"],
    ["ZF_Disjoint_Choices","disjoint_choices","i=j \\<and> x=y","i=j \\<or> x=y"],
    ["ZF_Sparse","sparse_labels","S`n \\<lesssim> Pi(n,B)","S`n \\<lesssim> 0"],
]
MATH = {name: (thy, old, new) for thy, name, old, new in TESTS}
AUDIT = {"proof_gap": "oracle dependency", "new_axiom": "Unexpected axioms beyond ZF",
         "missing_result": "Missing declared results", "new_theory": "Unexpected project theories"}
PROOF_ERROR = (r"Failed to (?:apply|finish|refine|show|match|solve|prove)|"
               r"OF: no unifiers|Proof failed|Failed to finish proof|Failed to retrieve literal fact")
BAD = (r"Outer syntax error|Inner syntax error|Malformed command|Undefined fact|Undefined constant|"
       r"Consumer thread failure|Type unification failed|Failed to load theory|"
       r"Failed to parse|Bad context|Bad name|Timeout|OutOfMemoryError")


def expect(condition, why):
    if not condition:
        raise RuntimeError(why)


def folder(theory):
    return ROOT / ("ZF" if theory.startswith("ZF_") else "HOL")


def inventory():
    with (ROOT / "inventory.tsv").open(encoding="ascii") as h:
        declared = list(csv.DictReader(h, delimiter="\t"))
    listed = {(a["file"], int(a["line"]), a["kind"], a["declaration"].split(".")[-1])
              for a in declared}
    expect(len(declared) == len(listed) == 182, "Unexpected inventory")
    found = set()
    for f in ROOT.glob("*/*.thy"):
        data = f.read_text(encoding="ascii")
        expect(not re.search(r"\b(?:sorry|oops|axiomatization|axioms|oracle)\b", data)
               or f.stem.endswith("_Audit"), "Check source " + f.name)
        for n, line in enumerate(data.splitlines(), 1):
            m = re.match(r"^(lemma|theorem) ([\w']+)(?:\s|:)", line)
            if m:
                found.add((f.name, n, *m.groups()))
    expect(found == listed, "Inventory mismatch " + str(found ^ listed))
    for result in MATH:
        altered(result)
    print(f"Source inventory agrees with all {len(found)} declarations.", flush=True)


def altered(name):
    thy, old, new = MATH[name]
    s = (folder(thy) / (thy + ".thy")).read_text(encoding="ascii")
    head = re.search(r"^(?:lemma|theorem) " + name + r":", s, re.M)
    expect(head, name)
    start = head.start()
    end = re.search(r"^(?:lemma|theorem|corollary|definition|end|section|context|locale)\b",
                    s[head.end():], re.M)
    expect(end, "No proof boundary for " + name)
    last = head.end() + end.start()
    block = s[start:last]
    statement = re.split(r"\n(?:proof|  (?:using |by ))", block, maxsplit=1)[0]
    expect(old != new and statement.count(old) == 1, "Mutation not unique in " + name)
    prefix = s[:start] + block.replace(old, new, 1)
    depth = len(re.findall(r"^begin\b", prefix, re.M)) - len(re.findall(r"^end\b", prefix, re.M))
    expect(depth > 0, "Unexpected nesting for " + name)
    return prefix + "\nend\n" * depth, (s[:start].count("\n") + 1, s[:last].count("\n"))


def build(*paths):
    cmd = [ISABELLE, "build", "-c", "-j1", "-o", "threads=3", "-o", "parallel_proofs=1",
           "-o", "timeout=360"]
    for p in paths:
        cmd.extend(["-D", str(p)])
    result = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
    return result.returncode, result.stdout + result.stderr


def check(name):
    th = MATH[name][0] if name in MATH else "ZF_Audit"
    src = folder(th)
    with TemporaryDirectory(prefix="positivity-") as d:
        p = Path(d) / "Check"
        shutil.copytree(src, p)
        label = "Probe_" + name
        root = (p / "ROOT").read_text(encoding="ascii")
        root = re.sub(r"session \w+ =", "session " + label + " =", root)
        root = re.sub(r"    (Shortlist|ZF)_Audit", "    " + th, root)
        if name == "proof_gap":
            root = root.replace("quick_and_dirty = false", "quick_and_dirty = true")
        (p / "ROOT").write_text(root, encoding="ascii")
        target = p / (th + ".thy")
        if name in MATH:
            contents, bounds = altered(name)
        else:
            contents = target.read_text(encoding="ascii").replace('"Shortlists_ZF."', '"' + label + '."')
            if name in ("new_axiom", "proof_gap", "missing_result"):
                f = p / "ZF_Disjoint_Choices.thy"
                s = f.read_text(encoding="ascii")
                if name == "missing_result":
                    s = s.replace("theorem disjoint_choices:", "theorem changed_name:")
                else:
                    test = ('axiomatization where probe_eq: "0=0"' if name == "new_axiom"
                            else 'lemma unattached_claim: "False" sorry')
                    s = s.replace("\nbegin\n", "\nbegin\n\n" + test + "\n", 1)
                f.write_text(s, encoding="ascii")
            elif name == "new_theory":
                (p / "Extra.thy").write_text("theory Extra imports ZF\nbegin\nend\n", encoding="ascii")
                contents = contents.replace("  imports\n", "  imports\n    Extra\n", 1)
            else:
                raise ValueError(name)
        target.write_text(contents, encoding="ascii")
        rc, out = build(p)
        err = "Unexpected response to " + name + "\n" + out[-3500:]
        expect(rc and not re.search(BAD, out), err)
        if name in MATH:
            expect(re.search(PROOF_ERROR, out), err)
            lines = [int(x) for x in re.findall(r'line (\d+) of "[^"\n]*/Check/' + th + r'\.thy"', out)]
            hits = [n for n in lines if bounds[0] <= n <= bounds[1]]
            expect(hits, err)
            msg = f"Proof rejected alteration in {th}.{name} at line {min(hits)}"
        else:
            expect(AUDIT[name] in out and "ZF_Audit.thy" in out, err)
            msg = "Audit rejected " + name
        print(msg, flush=True)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inventory", action="store_true", help="Only inspect source declarations and mutation targets")
    mode.add_argument("--controls", action="store_true", help="After the clean build try all negative controls")
    mode.add_argument("--one", choices=[*AUDIT, *MATH], help="Only try one negative control")
    args = parser.parse_args()
    inventory()
    if args.inventory:
        return
    print(subprocess.check_output([ISABELLE, "version"], text=True).strip(), flush=True)
    if args.one:
        check(args.one)
        return
    rc, result = build(ROOT / "HOL", ROOT / "ZF")
    expect(rc == 0, result)
    print("Clean build passed for Shortlists and Shortlists_ZF, including both audits.", flush=True)
    if args.controls:
        failures = []
        for name in (*AUDIT, *reversed(MATH)):
            try:
                check(name)
            except RuntimeError as e:
                failures.append(name)
                print(e, file=sys.stderr, flush=True)
        expect(not failures, "Review these controls " + ", ".join(failures))
        print(f"Rejected {len(MATH)} mathematical alterations and {len(AUDIT)} audit probes.")


if __name__ == "__main__":
    run()
