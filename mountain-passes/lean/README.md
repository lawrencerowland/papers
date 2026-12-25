# Planar mountain passes at fixed height distribution

Independent Lean 4 formalisation of Theorems 1 and 2 and the §4 sharpness proposition in [Draft 1, 21 December 2026](https://github.com/lawrencerowland/papers/blob/e6f6ac9f4b5636f5b9771845ec782230ac1d830b/mountain-passes/paper.md). All 13 original folder checksums matched the source snapshot. The [verification record](../verification.md) distinguishes formal and numerical checks. No numerical output enters a proof.

ChatGPT formalised the results under Lawrence Rowland’s direction. The manuscript remains Draft 1, awaiting independent review.

## Reproduce

Use Lean 4.24.0 as specified by `lean-toolchain`, Lake, Git and Python 3.9 or newer. The manifest pins mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From the root of a fresh checkout of this repository, fetch the relevant cached dependencies and run the build and audit.

```sh
cd mountain-passes/lean
lake exe cache get $(find MountainPasses -name '*.lean' -exec awk '/^import Mathlib[.]/ {print $2}' {} + | sort -u)
python3 verify.py
```

`python3 verify.py` runs `lake build` and checks [Claim.lean](Claim.lean). It requests `#print axioms` for 1,343 named declarations, including 1,058 theorems. Private declarations are checked in the source that defines them. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Thirteen in-memory changes must each fail at the intended step. They include reversing the pass optimisation, changing the saddle density, reversing the transport, excluding a merger at equality, counting every leaf in a single component and using the same split after exchanging the shares. These tests check the sensitivity of the proofs.

## Match to the paper

All declarations are in the `MountainPasses` namespace. The plane is ℂ with its real Euclidean structure. Area is Lebesgue measure restricted to the closed unit disc and divided by π. The law is its pushforward. The open symmetric band in the paper agrees with the metric ball by `density_interval`.

| Draft statement | Checked declarations |
| --- | --- |
| §1, supremum of actual path minima, endpoint and boundary restrictions | `minima`, `passHeight`, `InteriorPass` |
| §3, circle lemma with criticality | `InteriorPass.circle_contact`, `contact_critical`, `circle_gradient` |
| §3, angular length and polar integration with both constants in (2) | `polar_slice`, `polar_band`, `equation_two` |
| §3, inverse cutoff and divergence of ordinary truncated integrals | `Modulus.radius_spec`, `Modulus.osgood_tendsto` |
| Theorem 1, limit as ε decreases to zero | `infinite_density` |
| Theorem 1, finite density almost everywhere and one null set for all possible heights at a fixed law | `density_ae`, `exceptional_null`, `fixed_law_null` |
| Theorem 1, constancy on connected families in the uniform metric on C(D,ℝ) | `passMap_lipschitz`, `fixed_family` |
| §2, uniform law excludes every interior pass in the divergent regime | `uniform_no_pass` |
| §4, explicit C¹ terrain with a closed-disc gradient estimate | `Twin.c1`, `Twin.gradient_control` |
| §4, two strict global peaks and no other critical point except the saddle | `Twin.summit_values`, `Twin.strict_peaks`, `Twin.critical_iff` |
| §4, saddle chart, pass path and forced crossing | `Twin.saddle`, `Twin.interior_pass`, `Twin.bridge`, `Twin.must_cross` |
| §4, Lebesgue area and normalized upper estimate (3) | `Twin.band_volume`, `Twin.equation_three` |
| §4, optimal asymptotic order and the full existence statement | `lower_order`, `Twin.sharp_order`, `section_four` |

**Hypotheses.** `Modulus` uses continuity, monotonicity, concavity and the two normalizations on [0,1]. The hypothesis `osgood ω = ⊤` uses the nonnegative Lebesgue integral. `Regular` needs continuity on the disc, C¹ in the interior and the stated gradient estimate there at distances at most one. `Regular.of_closed` derives it from closed-disc differentiability and the corresponding within-disc gradient bound. Ambient values outside the disc play no role. The family theorem fixes P and Q, and allows both the divergent modulus and its constant to vary between members. It states that the image of the family has at most one height, covering the empty case.

**Proof choices.** A compact gap between two disjoint closed pieces would force every path minimum below the pass by a common positive margin. Compactness applied to relatively clopen subsets on the Q side then gives one contact point and all intermediate radii. Short rising segments exclude a nonzero derivative there. No optimal path, path-connected limiting set, isolated critical point or Morse condition is assumed. Angular periodicity moves the polar cut for each radius. Open intervals are squeezed between closed balls of radii ε(1−ε) and ε before applying the differentiation conclusion. The draft’s particular fine-chain proof has not been checked line by line.

## Independent witness for §4

Set E(t) = U(|t|) for |t| ≤ 1. Integrating the odd extension of ω with its argument clipped to [0,1] supplies a C¹ extension of E. The terrain is

```math
f(x,y) = E(x)-4E(x)^2-E(y).
```

Its strict global maxima occur at (±U⁻¹(1/8), 0) with height 1/16. The only remaining critical point in the disc is the origin. Signed square roots of the two axis potentials give a homeomorphism on open neighbourhoods taking the terrain to x²−y². The horizontal segment joins the summits at pass height zero. Every path remaining at or above that height must cross the origin. The gradient estimate holds with M = 24.

For ρ = U⁻¹(ε), the central rectangle has area at most 16ε. The rest splits according to whether E(x) ≤ 3/16 or E(x) ≥ 3/16. Vertical slices give the truncated integral and horizontal slices bound the outer contribution. Fubini yields a total area at most 272ε + 256ε ∫_ρ^1 dr/ω(r). For every normalized modulus and every 0 < ε < 1/2, equation (3) follows with the constant 136/π. Under divergence the normalized density has order Θ(∫_ρ^1 dr/ω(r)) as ε decreases to zero. The proof for the lower comparison absorbs the finite tail from R to 1.

**Scope.** This proves the §4 proposition by a different example from the polar construction in the draft. Its law is the actual pushforward of this terrain. The [anonymous merge trees paper](../../anonymous-merge-trees/) asks a separate inverse question.

## Theorem 2

Start with [the statement](Claim.lean#L55) and [the precise conclusions](MountainPasses/Ridge/Prescribe.lean#L20-L48). `Tree.prescribe` takes an arbitrary finite full binary tree with distinct leaf and internal labels. The sites, weights and strict order of **all** internal heights are fixed. The heights may range over the entire open region respecting that order. The family is continuous in the C¹ norm on the closed disc, with locally uniform bounds for the gradient modulus. It makes no assertion across ties or changes of order.

The measure in (1) is the restriction of normalised disc area to the component, pushed forward by height. Its total mass is the component’s fraction of the disc. At a saddle height the two branches have already joined. [Two hills](MountainPasses/Ridge/TwoHills.lean#L58) instantiates the theorem with the square-root modulus, fixed sites at −½, 0, ½ and any two positive constant shares adding to one.

| Part of the construction | Where to look |
| --- | --- |
| Exact area near a saddle | [Mean correction](MountainPasses/Ridge/Saddle/Balance.lean#L76), [constant density](MountainPasses/Ridge/Saddle/LocalDensity.lean#L75), [gradient estimate](MountainPasses/Ridge/Saddle/SaddleRegular.lean#L76) |
| One reference landscape | [Local saddle formula](MountainPasses/Ridge/Model/SitesRegular.lean#L108), [components](MountainPasses/Ridge/Model/Grouping.lean), [change of heights](MountainPasses/Ridge/Model/Retime.lean) |
| Area on each branch | [Smooth weights](MountainPasses/Ridge/Weights/Samples.lean), [weighted identity](MountainPasses/Ridge/Weights/WeightLaw.lean#L62), [ordinary area](MountainPasses/Ridge/PlainArea.lean#L96) |
| Transport and position | [Area transport](MountainPasses/Ridge/Area/Ordinary.lean#L85), [placement of any finite set](MountainPasses/Ridge/Area/Sites.lean#L81), [assembled family](MountainPasses/Ridge/Assembly.lean) |
| Paths and trees | [Optimal route](MountainPasses/Ridge/Walking.lean#L83), [in-order theorem](MountainPasses/Ridge/InOrder.lean#L90), [labelled tree](MountainPasses/Ridge/Tree.lean), [ancestor proof](MountainPasses/Ridge/Traversal.lean#L104), [general theorem](MountainPasses/Ridge/Prescribe.lean#L107) |

**How the proof differs from the manuscript.** The saddle uses a different sector width and a smooth correction that returns the exact area lost at the seam. A fixed reference terrain is rescaled in height by a smooth increasing map, affine near every merger height. Smooth local weights give the required leaf contributions. Three successive changes of coordinates along columns, rows and columns preserve the marked diameter. A radial change fixes the boundary formula. Finally, smooth area-preserving rotations with small supports put all critical points at the requested sites.

This proves the main existence and continuity assertions. The particular ODE flow of §11, the exact local rescalings of §12, the alternative input in terms of edge densities and the §13 comparison are outside this proof.
