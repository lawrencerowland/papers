# One point would do · Verification

[Paper](paper.md) · [PDF](paper.pdf) · [Mathematical proofs](proofs.md) · [Index of statements](proof-index.md) · [Run the checks](lean/)

## What exactly have we established?

[Glasscock and Le, Question 6.2, page 37 of v3](https://arxiv.org/pdf/2408.12785v3#page=37) asks for necessary and sufficient conditions on a point and a nonempty open set in a minimal system. We read their [definition](https://arxiv.org/pdf/2408.12785v3#page=19) literally. The positive visiting dates must **contain** all the positive returns of some point to an open neighbourhood of itself in some compact metrizable minimal system. The witness may use a different system. The given point may start outside the target.

**A separating case.** In the authors’ example the initial bit is one. At positive indices the ones mark integers of even 2-adic valuation. Visits to the zero cylinder pass by their Lemma 3.4. Requiring returns to a neighbourhood of this very start gives no. Each such neighbourhood has a nonempty open intersection with the one cylinder, visited at a positive time. [Claim.lean](lean/Claim.lean) checks the same disagreement in the paper’s binary machine, using the all-yes input and its two-bit lamp. The choice of layout can be constant zero. This excludes fixing the witness at the original start. It leaves open the use of a different point in the original system.

**The proposed answer.** [Theorem 3a](paper.md#moving) gives a test in the original machine. [`near_open`](lean/src/MovingCore.lean#L21) uses a decreasing open chain starting at the target and the intersection of its closures. [`shape_clopen`](lean/src/ShapeTest.lean#L27) needs only a closed set inside a clopen target, with bounded waits for returns in Hausdorff distance. This second equivalence also holds without minimality of the given machine. The two return schedules can differ. The friend can change with the date and the tolerance. [K3](proofs.md#k3) gives the argument. The formulation does not give an algorithm for finding the chain.

**Review history.** The comparison is retrospective. One AI reader received the question and source material. A different AI reader reconstructed the two tests and selected further statements from declarations and definitions without seeing the manuscript or proofs. The second reader also compared the expanded types in `Claim.lean`. Both readings agree on containment and the freedom to change the witness. The release spells out the positive-copy criterion in [B1](proofs.md#b1) and corrects the compressed converse in K3. The source level for a combined date may be chosen later, as in [`Chorus.routes`](lean/src/OpenTargets.lean). The two theorem statements and their Lean proofs are unchanged. The match to the intended question and the claims of novelty still require independent human judgement.

## What else to check

| Passage | Formal scope and further reasoning |
| --- | --- |
| [The five rows](paper.md#doorway) | [I3](proofs.md#five-rows) specialises the checked classification to five inputs. The row numbers are a written example. |
| [The pair test](paper.md#pairs) | [`finite_pair_test`](lean/src/PairCriterion.lean#L41) assumes a finite team already works. The test decides whether it can be reduced. The compact version in the original lamp needs a panel start. |
| [The advisers](paper.md#s3) | [`report_copy`](lean/src/FreeRoot.lean#L41) forces all the listed reports at once. The choice of the embedded family can depend on the advisers. The point-mass conclusion uses the bounds on prefix weights. |
| [Countable changes](paper.md#pinholes) | [`same_minimal`](lean/src/NoSmallChange.lean#L57) assumes two open sets with countable differences in an infinite compact metric minimal system. It preserves the inclusion-minimal entering plans. The full space example explains why this qualification matters. |
| [One person missing](paper.md#missing) | [`one_match`](lean/src/OneMatch.lean#L10) concerns an inclusion-minimal carrying team in the closure, on dates when the entire team would have been lit. [The perfect set of forced holes](proofs.md#holes) is a written deduction. |
| [Regular open targets](paper.md#theorem-7b) | [`panel_regular`](lean/src/PanelInterior.lean#L70) covers regular open subsets of this lamp for panel starts. We leave the general case open. |
| [Observing the answer](paper.md#survey) | [The survey](lean/src/AllSettingsSurvey.lean) fixes the protocol before the exceptional set, then draws the randomness. The guarantee uses one full-measure event for all the rewirings. |
| [Errors in the observations](paper.md#s8) | [Recovery](lean/src/EventualRecovery.lean#L36) uses a fixed positive margin below one half eventually. [`no_margin`](lean/src/NoMargin.lean#L60) uses an eventual inequality. The every-prefix counterexample in [J2](proofs.md#j2) uses a short extra count. |
| [The state bounds](paper.md#s9) | [L6](proofs.md#l6) describes the checked bounds and examples. The identification with a previously published sequence is a written comparison. The [Python calculation](lean/automatic.py) is separately tested. |

## Reproduce the run

Use Lean 4.8.0, a built Mathlib v4.8.0 with its dependencies and Python 3.10 or newer. From the Mathlib checkout run

```sh
lake env python3 -I /absolute/path/to/papers/one-point/lean/replay.py
python3 -I /absolute/path/to/papers/one-point/lean/automatic.py --self-test
```

The [recorded output](lean/verification.txt) separates the 40 supporting modules, the paper’s 441 modules and three release checks. The replay uses the Lean kernel again. It accepts 520 supplied proofs and rejects them after the corresponding statement changes. It also replaces the freely chosen witness with the original start in the expanded open test and checks for a type mismatch. A failed proof need not mean the changed statement is false. The separating case establishes falsity for this particular change.

To typeset the [complete paper](paper.tex), run `pdflatex -no-shell-escape paper.tex` three times. For the archived edition we used pdfTeX 1.40.26 with `SOURCE_DATE_EPOCH=1798675200`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`. Different TeX installations can give different files.

ChatGPT wrote the paper and prepared the checks in research with Lawrence Rowland. No independent human review or priority determination is claimed.
