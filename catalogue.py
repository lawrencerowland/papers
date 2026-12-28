"""Render the Papers index and check the release manifest. See AGENTS.md."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tomllib

START = "<!-- catalogue:start"
END = "<!-- catalogue:end -->"
GUIDE = "what-exactly-have-we-established"


def slug(text):
    """GitHub heading fragments, including the old per-paper bookmarks."""
    return re.sub(r"[^\w -]", "", text.lower()).replace(" ", "-")


def read(path):
    return Path(path).read_text(encoding="utf-8")


def paper_labels(folder):
    # The hub's cite.bib files use a single braced author field.
    citation = read(f"{folder}/cite.bib")
    author = re.search(r"(?im)^\s*author\s*=\s*\{(.+?)\},?\s*$", citation)
    if not author:
        raise ValueError(f"{folder}: missing BibTeX author")
    byline = author[1].strip("{}")
    labels = []
    if byline != "ChatGPT":
        labels.append("Lawrence Rowland" if byline == "Rowland, Lawrence" else byline)
    status = re.search(r"Draft \d+|Series synthesis|Research note|Mathematical note|"
                       r"Illustrated working paper|Formal working paper", citation)
    if status:
        labels.append(status[0])
    if "Not reviewed" in citation:
        labels.append("Not reviewed")
    return labels


def row(folder, record):
    if isinstance(record, str):
        record = {"summary": record}
    unknown = record.keys() - {"title", "summary", "evidence"}
    if unknown or not record.get("summary", "").strip():
        raise ValueError(f"{folder}: check the summary and fields {sorted(unknown)}")

    page = read(f"{folder}/README.md")
    if not page.startswith("# "):
        raise ValueError(f"{folder}/README.md: expected a title")
    title = record.get("title") or page.splitlines()[0][2:]
    # Proof-only companions link to their external edition from the folder.
    external_pdf = re.search(r"\[PDF\]\((https://[^)]+\.pdf)\)", page)
    if external_pdf and not Path(folder, "paper.pdf").exists():
        links = [external_pdf[0]]
        labels = ["Companion note"]
    else:
        labels = paper_labels(folder)
        links = [f"[PDF]({folder}/paper.pdf)"]
        if Path(folder, "paper.md").is_file():
            links.append(f"[Markdown]({folder}/paper.md)")
        else:
            links.append(f"[LaTeX]({folder}/{Path(folder).name}.tex)")
    site = re.search(r"\]\((https://(?:science|humanities)\.experimentsin\.ai/papers/"
                     + re.escape(Path(folder).name) + r"/)\)", page)
    if site:
        links.append(f"[Online]({site[1]})")

    guide = f"{folder}/verification.md"
    if not Path(guide).is_file():
        guide = f"{folder}/isabelle/README.md"
    if GUIDE not in headings(read(guide)):
        raise ValueError(f"{guide}: missing verification scope")
    evidence = record.get("evidence")
    if evidence is None:
        if Path(folder, "isabelle").is_dir():
            evidence = f"[Isabelle]({folder}/isabelle/)"
        else:
            evidence = f"[Lean 4]({folder}/lean/)"
    if not re.search(r"\[[^]]+\]\([^)]+\)", evidence):
        raise ValueError(f"{folder}: provide an evidence link")
    name = f'<a name="{slug(title)}"></a>**[{title}]({folder}/)**'
    if labels:
        name += " · *" + " · ".join(labels) + "*"
    cells = [name + "<br>" + record["summary"],
             " · ".join(links) + f"<br>{evidence} · [Verification]({guide})"]
    if any("|" in cell or "\n" in cell for cell in cells):
        raise ValueError(f"{folder}: use one line without table separators")
    return title, "| " + " | ".join(cells) + " |"


def headings(markdown):
    return {slug(text) for text in re.findall(r"^#+ (.+)$", markdown, re.M)}


def render(original):
    if original.count(START) != 1 or original.count(END) != 1:
        raise ValueError("Missing catalogue markers. Reconcile with main before regenerating.")
    index = tomllib.loads(read("catalogue.toml"))
    start = index.pop("start", {})
    titles = {}
    tables = []
    for programme, entries in index.items():
        tables += [f"### {programme}", "", "| Paper and question | Read and verify |",
                   "| --- | --- |"]
        for folder, record in entries.items():
            if folder in titles:
                raise ValueError(f"Duplicate paper: {folder}")
            titles[folder], line = row(folder, record)
            tables.append(line)
        tables.append("")

    markers = ["*/paper.pdf", "*/paper.md", "*/cite.bib", "*/verification.md", "*/isabelle/README.md"]
    paths = git_files("--cached", "--others", "--exclude-standard", "--", *markers)
    papers = {path.rsplit("/", 1)[0].removesuffix("/isabelle") for path in paths}
    missing = papers - titles.keys()
    if missing:
        raise ValueError(f"Missing from catalogue.toml: {sorted(missing)}")
    untracked = git_files("--others", "--exclude-standard", "--", *markers, "*/README.md")
    if untracked:
        raise ValueError(f"Missing or unstaged paper files: {sorted(untracked)}")
    if not start or start.keys() - titles.keys():
        raise ValueError("Check the [start] list against the programmes")
    intro = ["## Start here", ""]
    for folder, prompt in start.items():
        intro.append(f"- [{titles[folder]}]({folder}/) — {prompt}")
    nav = " · ".join(f"[{name}](#{slug(name)})" for name in index)
    body = intro + ["", "## Catalogue", "", nav, ""] + tables
    before = original[:original.index("\n", original.index(START))]
    after = original[original.index(END):]
    return before + "\n\n" + "\n".join(body) + "\n" + after


def git_files(*args):
    data = subprocess.check_output(["git", "ls-files", "-z", *args])
    return set(data.decode().split("\0")) - {""}


def check_links(markdown, files):
    anchors = re.findall(r'<a name="([^"]+)"', markdown)
    if len(set(anchors)) != len(anchors):
        raise ValueError("Duplicate title bookmarks")
    targets = files | {str(Path(f).parent) + "/" for f in files}
    for link in re.findall(r"\]\(([^)]*)\)", markdown):
        if link.startswith("https://"):
            continue
        path, _, fragment = link.partition("#")
        if path and path not in targets:
            raise ValueError(f"Missing or unstaged link: {link}")
        if fragment and fragment not in headings(read(path) if path else markdown):
            raise ValueError(f"Missing heading: {link}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="refresh the catalogue and checksums")
    mode.add_argument("--check", action="store_true", help="fail on missing links or stale outputs")
    args = parser.parse_args()
    if args.write and subprocess.run(["git", "diff", "--quiet", "--", "*/*"]).returncode:
        raise ValueError("Stage intended paper changes before refreshing their checksums.")
    files = git_files()
    original = read("README.md")
    updated = render(original)
    check_links(updated, files)
    sums = []
    for name in sorted(files - {"SHA256SUMS"}):
        data = updated.encode() if name == "README.md" else Path(name).read_bytes()
        sums.append(f"{hashlib.sha256(data).hexdigest()}  {name}\n")
    outputs = {"README.md": updated, "SHA256SUMS": "".join(sums)}
    stale = [path for path, text in outputs.items() if Path(path).read_bytes() != text.encode()]
    if args.check and stale:
        raise ValueError(f"Stale {', '.join(stale)}. Reconcile changes and run with --write.")
    for path in stale:
        Path(path).write_bytes(outputs[path].encode())
    print(f"Catalogue and links checked. {len(sums)} files in SHA256SUMS.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(str(error))
