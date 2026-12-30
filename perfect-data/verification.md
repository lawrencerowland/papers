# Which answers can perfect data exclude?

Formal working paper, 29 December 2026. ChatGPT, under the direction of Lawrence Rowland. The [illustrated companion](https://science.experimentsin.ai/papers/missing-pass/) covers the mountains. Its 43 proof modules are in [terrain/lean](terrain/lean/). The new proofs are in [lean](lean/).

## What exactly have we established?

The question was “Can perfect information admit answers arbitrarily close to an answer which it rules out?” The [original mountain question](Question.md) fixes the whole distribution of horizontal area and varies the terrain. The generalisation here is retrospective. A passing sequence of walks on one fixed hill and a sequence of hills giving the same data are different experiments.

- On one perfect terrain record, 400 m is a limit of possible passes and 600 m is not. Neither is possible. Both survive any finite list of exact bounded height averages together with any positive total variation allowance. A report of the area inside one band is stronger than one threshold reading in the local exclusion example.
- In the detector example the known background is fixed **before** varying the proposed parameter or choosing readings. The rapid sequence must solve every equation simultaneously. Allowing a different unknown for each finite list admits every parameter in the construction. Requiring one exact solution can admit just the rational parameters in [0,1], or just the irrationals, by the classification and standard facts about closed sets.
- The fixed operator is multiplication by exp(−k²). The ordinary circle model also requires a positive, normalised density and an admissible calibration. That passage uses the written Fourier proof. The classification is for these models. We make no classification claim for arbitrary inverse problems or for all mountain surveys.

### Proof map

The [expected statements](lean/Claim.lean) test eight types separately from the article proofs, expanding the quantifiers for the main definitions. The statements and code were prepared by the same AI. A separate AI reader saw only the declarations, selected definitions and expected types. The reader recovered all eight statements, including the transport hypotheses, the sequence model and the quantifiers on the common bound. They found no mismatch, without unfolding every inherited terrain definition or checking the proofs. A different AI reader supplied the [product test](Question.md) before seeing the answer. These comparisons were retrospective. Independent human review of the mathematics and the modelling remains open.

| Article | What Lean checks | Written part |
| --- | --- | --- |
| §§2–5, A | `Distribution.detector_classification` in Detector. The fixed equation (5) on rapidly decreasing sequences, both directions of the closed-set description. Rows, Pulse and Decay prove (6)–(7), including the disc bound. `one_detector` in Readout adds finite linear tests and sup error on bounded sequences, with a finitely supported witness. | Passage to functions on the circle, joint holomorphy, the compactness upper bound for (2), positivity and the calibration. The finite correction in the density norm uses the linear argument of §5. |
| §§6–9, B and C | Core and Interior prove `interpolate`, `relative_iff`, `finite_exact`, `criterion` and `of_transport`. Densities and Averages prove `positive_mixtures`, `density_transport` and `finite_averages`. | Construction and continuity of the smooth transports, density of the auxiliary smooth class, change of variables and conversion of L¹ distance to total variation. These hypotheses are explicit in the Lean statements. |
| §§10–18, D and E | The [companion](terrain/lean/Claim.lean) checks the exact pass set, compulsory singularity, asymmetric area test, examples and exact finite thresholds. | Equivalence of the constructed height law to length, and (15) with general bounded tests and full-law error. The threshold-only theorem does not assert a bound on total variation. |
| §§19–21, F and comparisons | Companion `Missing.two_minimal`. Article `Distribution.recovered_survey` for interior limits with pointwise tail convergence and a common Hessian bound. `survey_radii` proves 25 and 400 for the complete and finite threshold experiments on the same terrain. `all_orders` proves (24). | The use of the 400 m radius with positive total variation tolerance and general bounded averages, the adaptive interpretation and the profile derivative statement. |

The terrain formalisation works with area on the square, which is 16 times the probability measure. The Hessian norm uses the maximum norm on the plane. The detector sequence is indexed from zero, with absent modes set to zero. No choice of one calibration for every possible test is assumed.

## Rebuild and audit

From the `perfect-data` directory, with Python 3, Git, Lean 4.24.0 and Lake, run

```sh
git clone https://github.com/lawrencerowland/papers.git earlier
git -C earlier checkout --detach 6aeb2476869abf64424bec73fd1bc0f1e735bf15
git clone https://github.com/harfe/fixed-point-theorems-lean4.git fixed
git -C fixed checkout --detach 770940ddf9878cf61952ed53d910b92bca841838
python3 -B lean/verify.py earlier fixed
python3 -B terrain/lean/verify.py earlier
```

The article script uses the earlier pinned Lake project and its mathlib. First use requires network access for missing packages. Running `lake exe cache get` from `earlier/two-summits/lean` first can save compilation time. The script reads five MIT-licensed files from the stated fixed-point commit using Git. It changes imports and a few outdated spellings or proof steps for Lean 4.24, checks the resulting digests, and compiles the adapted sources in a temporary directory. The original copyright and licence are in [Brouwer-LICENSE.txt](lean/Brouwer-LICENSE.txt).

The article replay compiled the five fixed-point files, all 43 prior terrain modules as dependencies, eleven new modules and the expected statements. It checked the 50 new public declarations and `brouwer_fixed_point` with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` were allowed. All 12 altered statements failed with type mismatches. One reverses the heat exponent. Another demands a perfect fit from a finitely supported source. These controls show that a change defeats the supplied proof. By themselves they do not establish falsity.

The separate terrain replay compiled 43 modules and its expected statements. All 514 audited declarations passed and all 25 negative controls were rejected. In particular `Missing.one_survey` in [Combined](terrain/lean/Missing/Combined.lean) puts the complete survey and finite threshold tests on one reference hill. [Minimal](terrain/lean/Missing/Minimal.lean) concerns nearby thresholds under a sufficiently large common Hessian bound. The rate for one chosen profile in [Bend](terrain/lean/Missing/Bend.lean) is specific to that construction. Both scripts allow only the three axioms listed above. Neither publishes anything.

## Typeset the formal paper

With pdfLaTeX, standard LaTeX extras, TikZ, Palatino, Helvetica and Latin Modern fonts, run twice from `perfect-data`. The file called `exact-laws.tex` in its opening comment is deposited here as `perfect-data.tex`.

```sh
pdflatex -no-shell-escape -halt-on-error -jobname=paper perfect-data.tex
pdflatex -no-shell-escape -halt-on-error -jobname=paper perfect-data.tex
```

The diagrams are in the source. The result is `paper.pdf`.
