# Formal philosophy

[Whose necessity?](../whose-necessity/verification.md) and [Who is speaking?](../who-is-speaking/verification.md) each have a page-by-page proof guide. Each link opens the line that introduces the corresponding declaration. [IVBase.lean](IVBase.lean) is shared. All 93 original Lean sources retain their text. The same commands also test the expected statements for [Whose necessity?](whose-necessity/checks/Claim.lean) and [Who is speaking?](who-is-speaking/checks/Claim.lean).

## Replay both papers

Run from the repository root with Python 3.9 or newer, Lean 4.33.1 and its leanchecker on the path.

```sh
python3 -B lean/replay.py whose-necessity --fresh --controls
python3 -B lean/replay.py who-is-speaking --fresh --controls
```

With Lean 4.8.0 omit `--fresh`. Each run builds in isolation and checks the dependency reports against the declaration index. The controls change temporary copies. The closing PASS includes the requested negative tests. The paper guides explain the scope of the separate finite calculations.
