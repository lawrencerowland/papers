# Adding or revising a paper

Apply [the hub’s review guide](CONTRIBUTING.md) as soon as a paper is selected, before starting any new proof. Keep the original question and a case that separates two possible readings. Use the existing verification page and replay command. Describe any unchecked step in words a reader can assess without reading the code.

Use a fresh agent for the question and a different agent for the reading of the declarations or calculation. Give each only the inputs specified in the guide. If a reading cannot be arranged, record it as outstanding. Keep AI checks distinct from human review.

Before release, rerun affected checks, verify the links from [Papers](README.md) and refresh [SHA256SUMS](SHA256SUMS) for changed files. Preserve unrelated work and the paper’s attribution and review status.

## Updating the catalogue

From current `main`, add `folder-name = "One question or finding."` in reading order under the appropriate programme in [catalogue.toml](catalogue.toml). Put a synthesis first. Use the examples for unusual evidence links or titles. Keep `[start]` curated separately. If resuming an older branch, port its hand-written README entries to the index.

Stage the paper files and index, then run `python3 catalogue.py --write` at the root (Python 3.11+). Review and stage `README.md` and `SHA256SUMS`, then run `python3 catalogue.py --check`. Before pushing or merging, fetch `main` again. If it moved, combine the paper files and records, regenerate both outputs and rerun the checks. Never replace newer work with an old README or checksum list.
