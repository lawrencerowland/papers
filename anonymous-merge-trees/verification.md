# Verification and proof audit

**Paper 2 · Draft 1 · 21 December 2026 · Not reviewed**

The [paper](paper.pdf) gives proofs. This record separates those arguments from independent implementations of finite checks. The implementations were written in the same research session. They are not an independent mathematical review.

## What exactly have we established?

**Do island areas tell us which merger came next?** Each waterline gives an unordered list, with no island names carried forward. In the [four-peak example](paper.md#6-two-individually-harmless-crossings), switching at either crossing alone leaves merger 1 feeding merger 2. Switch at both and it feeds merger 3, with identical lists.

The [calculation](checks/crossings.py) checks all four choices at 769 cuts. The claim at every height and the general recovery criterion depend on the paper’s mathematical arguments, which await independent review.

## Scope of the inverse problem

Each branch carries an atomless measure with full support. An incoming and outgoing face are distinguished at every merger, and the two inputs become their sum. Counts are exact. The observation is a multiset, including repeated entries. Ordinary vector readings on one component remain paired within the component. The divergent-sequence assertion in §23 allows independent lists instead, with a common time change across the finitely many tests.

The object recovered is the parent map of internally ranked events and their heights, up to permuting leaves. The local metric compares those tree heights via the ultrametric on the leaves. Perturbations are measured on the observed lists, not in a derivative norm on the generating function. In particular a local stability radius is a property of a fixed source and operator. There is no single sampling density or positive noise allowance valid for every model in the paper.

## Exact arithmetic and enumeration

| Program | What was checked | Recorded output |
| --- | --- | --- |
| [switches.py](checks/switches.py) | Full chronological reachability versus a direct switch or one through the sibling. Bandwise affine examples use exact rational contact intervals and iteration to closure. | [switches.txt](results/switches.txt) |
| [crossings.py](checks/crossings.py) | Both individual swaps and their composition at depths 1/3 and 2/3. All combinations agree in area and in total first moment at 769 cuts. | [crossings.txt](results/crossings.txt) |
| [decoder.py](checks/decoder.py) and [enumeration.py](checks/enumeration.py) | Local matching and parent reachability versus an independently generated set of ranked forests. | [enumeration.txt](results/enumeration.txt) |
| [multiplicities.py](checks/multiplicities.py) | The multiplicity from choices among extant sizes versus all ranked trees through ten leaves, and explicit forests for two larger examples. | [multiplicities.txt](results/multiplicities.txt) |

**Switches.** In 350 generated binary trees of four to ten leaves, four budgets gave 7,000 starting-event decisions. Both tests agreed every time. Of these, 4,721 lacked a wrong destination, 2,240 admitted a direct switch and 39 required the intermediate sibling for that starting event. The random seed is fixed in the script. The separate sharpness tests check discrepancies at 1,025 depths for three values of the small parameter in each example. The lower bounds for all alignments follow from Theorem A.

**Finite certification.** The matching subroutine agreed with exhaustive permutations on all 531 bipartite graphs of equal part size zero to three. For the tree enumeration, each active block of size b has area bx/n at depth x. The event depths are 1/2 + j/(8n). The samples include these depths, the two endpoints and 1/2. Thus the total growth per event step is small compared with a unit of block size. Equal area values still retain all their multiplicities.

The enumeration generated 9,679 unordered ranked trees with two to ten leaves. Their 2,435 distinct histories led to 18,623 candidate-parent sets for the nonfinal events. These sets agreed exactly with the projections of all parent maps in the same history class. This stronger equality occurs for the chosen test family. For general data the algorithm produces a superset. It certifies a unique map if all the sets are singletons. An inconclusive output is not a proof of ambiguity.

For the two crossing trees a single area channel left both parents in the first candidate set. With area paired with the unnormalised first height moment, the first successful dyadic grids tested had 64 and 256 intervals respectively. The result repeated with deterministic alternating errors of 1/100000 per coordinate, reversing and rotating list order between cuts. These mesh sizes describe these runs alone. The four-leaf examples use rational arithmetic. The precise continuity assumption matters because the exchanged tree in §6 has jumps in its edge densities.

**Many trees.** For the nine-leaf schedule the direct enumeration produced six ranked trees and two unranked shapes. For eighteen leaves the specific subfamily in §18 has 11,520 ranked trees and at least three shapes. Full enumeration for the same schedule produced 17,280 ranked trees and four shapes. These differences are expected because the construction constrains which kinds of four may join. The general multiplicity of ranked shapes from a size history is an earlier coalescent result, discussed in §28 of the [paper](paper.md) and its reference [14].

## Numerical experiments

**A fixed law.** [calibration.py](checks/calibration.py) uses a radial cutoff of a quadratic saddle. Set v equal to squared radius divided by the squared model radius and write z = s + bu with u = v cos(2θ). Under area, v is uniform on [0,1]. Mixing the angular arcsine laws against the radial cutoff β gives the kernel

```math
L(s+bu)=\frac{\alpha}{0.7\pi b}\int_{|u|}^1
     \frac{\beta(v)}{\sqrt{v^2-u^2}}\,dv .
```

Here β equals one through 0.4 and decreases smoothly and symmetrically to zero at 1, so its integral is 0.7. We take b = 2⁻¹⁶ and α = 2⁻⁹. Three such contributions and a constant baseline 6 give the same raw law for every truncation. The test uses the constant, the first three powers of height and the indicators of the three events. In each band they reduce to five independent local functions. A 96-node rule supplied the correction coefficients. A 177-node rule then integrated the signed contributions. All seven residuals were below 10⁻¹⁶ in magnitude. The smallest estimated lower bound for the raw residual density was above 0.88. The uniform matched total-variation bounds decreased from about 6.15 × 10⁻⁷ to 3.45 × 10⁻⁹. [Output](results/calibration.txt).

In an initial test some offsets were smaller than the floating-point spacing at the event. Forming z and comparing it directly with the threshold incorrectly rounded points onto the event. Comparing the signed offsets against (threshold − s)/b avoids that cancellation. The reported runs use this correction. The quadrature errors are empirical, without interval certification.

Inside the unchanged positive core we chose an admissible dyadic interval a quarter of the truncation width. The analytic logarithmic lower bound holds throughout this interval. It verifies the loss ordering and leakage test, so this check need not find the largest admissible interval. The two outgoing codes are 4, 2, 7 and 4, 6, 7. Every combination of signed errors ±0.249 at each event decoded correctly.

**Many bad parameters.** [cantor.py](checks/cantor.py) checks integration by parts for orders zero to two using separate quadrature orders and an explicit differentiated bump. The initial transform is a difference of translated bumps satisfying (10). It isolates the gap calculation from the saddle realisation. For 16 to 64 surviving intervals the roots stayed strictly ordered. The maximum absolute discrepancy in the integral identity was below 5 × 10⁻¹². See [cantor.txt](results/cantor.txt). Neither the existence of uncountably many roots nor the Hausdorff dimension is inferred by numerical extrapolation.

**Transfer to higher supports.** [transfer.py](checks/transfer.py) uses the constant and the first eight dyadic exponential weights. The low contribution is a logarithmic density supported between heights 0.5 and 0.515. A finite Gram system on [0.60, 0.84] gives the Riesz representatives for 22 translations. A separate 79-node spatial rule and 90-digit arithmetic recovered the nine integrals to relative error below 10⁻³⁸, including after weighted averaging. [Output](results/transfer.txt). The smoothing conclusion for the actual continuum of translations uses integration by parts and Sobolev embedding. No finite Gram system proves the infinite assertion.

## Checks a reader can make on the proofs

1. **Endpoint convention.** A switch stays on one face of an event. A competitor cannot pass through a vertex as if it were a continuing edge. Subtracting the multiplicities on the two faces identifies the gained and lost values because the positive coordinate increases strictly at a join.
2. **Closed covers.** Waiting on a branch does not require that it match the rival at every intermediate point. Only simultaneous closeness at the switch is used. A prescribed destination may require more than two switches. The reduction to two is for reaching some incorrect parent.
3. **Smoothness.** The proof in §21 must account for both the height and the area form. A positive weight recovers the edge density from the derivative of the reading. Equality of all jets allows the densities to glue in normalised angular coordinates. Smoothing a nonmatching seam preserves the sum at every height and gives an approximation, not an exact identity.
4. **Critical parameter sets.** Zeros need not be simple. The countable charts in §10 use the first nonvanishing derivative in the parameter. In §11 the restriction of the signed variation to the closed equal-area set vanishes because the signed measure is zero there on every subinterval after subtracting the complementary gaps.
5. **Fixed law.** The positive singular contributions are fixed before the tests. Truncation and signed correction change only their distribution over branches. The regular residual is formed after subtracting those very same corrections. Its positivity is ensured by choosing their suprema small relative to the smallest leaf allocation.
6. **Infinite measurements.** The output of the transfer lemma is smooth because a spatial derivative of the translated average can be transferred to the parameter dependence of the Riesz representative. A single fixed translate would only be square integrable. In the other direction compactness is at a fixed cut and fixed list length. This gives one finite prefix uniformly over all cuts of a fixed source because the inverse on lists of subprobabilities is uniformly continuous. The required accuracy is still source dependent.
7. **Large parameters.** The lower support estimate uses the upper tail strictly above the cut and the absence of atoms. The exceptional-interval sum handles near zeros of the Blaschke product by truncating the logarithm before taking the supremum on each interval. A statement only about exact zeros would not justify the step.

## Reproduction and file integrity

Run `python3 -B verify.py` in the paper directory with assertions enabled. The recorded run used Python 3.12.16 and the versions in [requirements.txt](requirements.txt). The TeX file is self-contained apart from the five supplied diagrams and normal font and package dependencies. Tectonic 0.17.0 produced the checked rendering. [math_text.py](checks/math_text.py) adds text extraction mappings for the two Computer Modern symbol fonts and compares every page image before and after. The PDF remains a typeset paper. The TeX source is the authoritative form for copying equations.

[pdf.py](checks/pdf.py) renders each page, checks body bounds and status labels, resolves the document outline and internal destinations and compares the reference URLs with the source. It makes no external web requests. All pages were also examined visually. See [PDF checks](results/pdf.txt) and [font checks](results/math_text.txt). The [repository manifest](../SHA256SUMS) lists SHA-256 checksums for this edition. It provides a local integrity check, without a time certification or priority claim.
