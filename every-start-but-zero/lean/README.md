# Every start but zero

Working paper, 27 December 2026. Research with Lawrence Rowland. Proposed negative answer to [Question 6.5, pp. 38–39 of Glasscock and Le](https://arxiv.org/pdf/2408.12785v3#page=38), including the stronger hypothesis immediately after the question. No claim of priority or independent review.

## Begin with the statement

`src/ShiftProblem.lean` uses positive integers as an actual subtype and takes dense positive orbits as the definition of minimality. Time zero appears in the construction only. The operation is the backward shift A − n of a set of positive times. Membership of t means n+t belongs to A. Positive shifts do not include zero. Compare the preprint at §§1, 2, 3.3 and 6. The companion results about dynamically thick sets are not used.

* `extreme` gives one set all of whose positive shifts are dynamically central syndetic even though it fails the condition itself.
* `answer` witnesses the strict difference between the family sum and the original family. `dual_answer` gives a set of pointwise recurrence with no positive shift of that kind.
* `excludes_FS` in `Boundary.lean` proves the separate claim about finite sums. Indexing the sequence by nonnegative integers instead of positive integers reindexes its terms. Each term is positive. Repeated values at distinct indices are allowed.
* `failure` in `Returning.lean` excludes the return set of any recurrent point to its own open neighbourhood. The argument needs continuity but no compactness. This theorem is universe polymorphic. The final comparison in `ShiftProblem` quantifies over Lean's first universe of types. The same proof works for arbitrary compact metric systems.

## What to scrutinise

1. An altered word can replace a whole lower block. Two copies in each orientation are available. Verify `V_sub` for the address zero in block zero, then `replicated` and `present`.
2. Altering a positive address can introduce later false positives in its first block. `eventually_plain` gives agreement beyond a bound. The open set in `prepared` omits the early iterates of the chosen point. Check `aperiodic` and `no_period` to see why that point is still in the open set.
3. A return set is contained in the prescribed shift. There is no assertion that the two are equal or that the same point and open set work for every shift. The system is shared.
4. Check the start of any aligned block beginning with red in `leading`. The obstruction requires the later hit to be a multiple of a modulus depending on the earlier hit. This suffices for both the recurrence and finite-sums proofs.

## Reproduction

Use Python 3.10 or newer, Lean 4.8.0 and Mathlib v4.8.0 with its dependencies already built. The sources are self-contained apart from the usual library dependencies. The scripts use the Python standard library and make no downloads. In this directory run

```sh
python3 -I check.py
```

With Lean on PATH and Mathlib and its built dependencies on LEAN_PATH run `python3 -I replay.py`. Alternatively in that prepared Mathlib checkout run

```sh
lake env python3 -I /path/to/papers/every-start-but-zero/lean/replay.py
```

Library paths are resolved before changing directories. Make sure the compiler is available in the temporary directory in which the proof is built. The logs in `checks` use the first method.

## What was checked

* All ten modules build from scratch. The 81 named declarations include routine lemmas. Each has a `#print axioms` check. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Compiler warnings and missing audits are treated as failures.
* `Replay.lean` replays the modules through the same kernel with only library dependencies preloaded. Lean classifies 87 of the 261 constants as unsafe or partial auxiliaries. No theorem is skipped. The count of 101 theorem constants includes generated declarations.
* `Claims.lean` is compiled as written and again with the fourteen changes specified in `replay.py`. Each altered obligation must produce a type mismatch in its own region. This checks the sensitivity of the supplied proofs. A type mismatch alone does not refute a new proposition.
* `check.py` builds literal strings independently of Lean. It checks all 3,906 variants up to length 3,125, the global word through length 1,953,125 and the specified failure of two modified rules. The three-block test uses the legal change at address four at level two in the version with one copy per orientation. A loss of this particular invariant leaves open whether some other three-block construction works.
* The build does not establish the adequacy of the translation of the question, the comparison with the literature or priority.

## Guide to the modules

| Module | Subject |
| --- | --- |
| `Marks` | Two colours and a blank, the five blocks, addresses, first symbols. |
| `Ranges` | Limits of the words and their variants. Agreement after the first containing block. |
| `SmallBlocks` | Aligned subblocks including exchanged variants. |
| `Copying` | The survival of a selected copy. Every prefix of the diary and of a positive variant occurs with bounded gaps. |
| `Origin` | The only aligned red beginning, the resulting obstruction and aperiodicity. |
| `Uniform` | The compact minimal system defined by frequent prefixes. |
| `Witness` | One open neighbourhood for each shifted point after removing early errors. |
| `Returning` | Returns at multiples of a fixed integer, then exclusion at zero. |
| `Boundary` | No infinite sequence with every finite sum marked. |
| `ShiftProblem` | Explicit positive-time comparison, family sum and dual statement. |
