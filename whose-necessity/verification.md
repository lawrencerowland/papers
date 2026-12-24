# Whose necessity? Proof guide

[Read the paper](paper.md) · [Download the PDF](paper.pdf) · [Declarations by module and line](../lean/whose-necessity/declarations.tsv)

## What exactly have we established?

**Must the same person exist in every accessible world?** Under [Scott’s clause with profile tests](paper.md#when-a-description-has-to-recur), each world needs someone with the original profile. The witness can change.

In the [two-world table](paper.md#one-at-each-world), let blue mean absent. A is gold here and absent there. B is gold there. The profile returns even though A does not. [Lean checks the distinction](../lean/whose-necessity/checks/Claim.lean) in [`Bearer.direct`](../lean/whose-necessity/Closure.lean#L16) and [`Paper.changingDomain`](../lean/whose-necessity/Paper.lean#L183). Whether profile tests are the right properties to admit remains a philosophical question.

## Main declarations

[`Bearer.direct`](../lean/whose-necessity/Closure.lean#L16) gives the main profile test. [`Paper.roleEssence`](../lean/whose-necessity/Paper.lean#L47) and [`Paper.soleBearer`](../lean/whose-necessity/Paper.lean#L79) separate continuity of the role from continuity of its holder. See [`Paper.twoTables`](../lean/whose-necessity/Paper.lean#L106) for the case of Ada and Ben.

## Replay

Run from the repository root with Python 3.9 or newer and Lean 4.33.1 on the path. All imports come from the checked sources and Lean’s own distribution. The two papers share [IVBase](../lean/IVBase.lean).

```sh
python3 -B lean/replay.py whose-necessity --fresh --controls
python3 -B whose-necessity/check_tables.py
```

The same commands work with Lean 4.8.0 after omitting `--fresh`. The verifier works in a temporary directory and alters only disposable copies.

Both versions checked 16 modules and 294 declarations including 168 theorems. Lean 4.33.1 also passed a fresh kernel replay. The reported axiom dependencies were confined to `propext` and `Quot.sound`. Where a classical case distinction is needed, excluded middle is an explicit hypothesis. The verifier checks the expected reports and rejects placeholders.

The independent finite calculation evaluates the essence clause and profile matching at 15,360 points across 3,840 models with two worlds and two individuals. It checks all partitions, access relations and existence patterns on that grid. Six altered proofs failed. The source audit rejected an inserted placeholder.

The property range consists of the specified tests. The comparison between installations requires an additional philosophical argument. These proofs establish no existence claim about a deity.

## From the page to the proof

<a id="abstract"></a>

### 1. The central claim

See the precise profile theorem on page 5, its application to Godlikeness on pages 8–9, and the comparison criterion on page 12. The diamond is an illustration. The calibration conditions and the reading of intrinsicness remain open to argument.

<a id="question"></a>

### 2. Three promises

Stays combines existence and retention of the profile. Returns asks only for a match. The two versions of the exchange on page 9 and the loose installation on page 10 separate these claims.

[`Bearer.Stays`](../lean/whose-necessity/Closure.lean#L12) · [`Bearer.Returns`](../lean/whose-necessity/Closure.lean#L11) · [`Bearer.staysEnough`](../lean/whose-necessity/Closure.lean#L26)

<a id="essence"></a>

### 3. Definitions and the unrestricted case

Scott is the paper’s N. Its outer quantifier filters the candidate essences by A. Essence itself contains possession and the entailment requirement. E fills the role of existence. The full stock permits a property of just one pair.

[`TheoremIV.Model`](../lean/IVBase.lean#L7) · [`TheoremIV.Entails`](../lean/IVBase.lean#L14) · [`Bearer.Essence`](../lean/whose-necessity/Scott.lean#L16) · [`Bearer.Scott`](../lean/whose-necessity/Scott.lean#L19) · [`Bearer.fullMatch`](../lean/whose-necessity/Scott.lean#L86) · [`Paper.fullPoint`](../lean/whose-necessity/Paper.lean#L14)

<a id="reports"></a>

### 4. A person and a tree

The first proof uses four operations. If an essence is already available, the report operation suffices. The Loose table later provides an example where the report is unavailable.

[`Bearer.Names`](../lean/whose-necessity/Scott.lean#L36) · [`Bearer.Meetings`](../lean/whose-necessity/Scott.lean#L35) · [`Bearer.Freeze`](../lean/whose-necessity/Scott.lean#L37) · [`Bearer.Reports`](../lean/whose-necessity/Scott.lean#L38) · [`Bearer.transfer`](../lean/whose-necessity/Scott.lean#L63) · [`Bearer.anEssenceIsEnough`](../lean/whose-necessity/Scott.lean#L78) · [`Bearer.noReport`](../lean/whose-necessity/Indicators.lean#L92)

<a id="profile"></a>

### 5. Proposition 1

The exact profile is an essence. For arbitrary accessibility and varying existence the equivalence is direct. The representation theorem assumes classical bivalence, complements and all intersections. It does not require a sentence for every test.

[`Bearer.Admit`](../lean/whose-necessity/Qualities.lean#L11) · [`Bearer.Test`](../lean/whose-necessity/Qualities.lean#L10) · [`Bearer.Point`](../lean/whose-necessity/Qualities.lean#L13) · [`Bearer.Flag`](../lean/whose-necessity/Closure.lean#L10) · [`Bearer.Present`](../lean/whose-necessity/Qualities.lean#L14) · [`Bearer.direct`](../lean/whose-necessity/Closure.lean#L16) · [`Bearer.factors`](../lean/whose-necessity/Qualities.lean#L28) · [`Bearer.Complete`](../lean/whose-necessity/Range.lean#L10) · [`Bearer.Signature`](../lean/whose-necessity/Range.lean#L12) · [`Bearer.atomMeansSame`](../lean/whose-necessity/Range.lean#L23) · [`Bearer.representation`](../lean/whose-necessity/Range.lean#L36) · [`Bearer.completeProfile`](../lean/whose-necessity/Range.lean#L61)

<a id="bench"></a>

### 6. Proposition 2

Compare outputs after all finite words. For the trial, fix a finite list of complete profiles. The three final examples test independence by dropping one requirement at a time.

[`Bearer.Response`](../lean/whose-necessity/Bench.lean#L19) · [`Bearer.respectsResponse`](../lean/whose-necessity/Bench.lean#L24) · [`Bearer.coarsest`](../lean/whose-necessity/Bench.lean#L28) · [`Bearer.OneChange`](../lean/whose-necessity/Calibration.lean#L11) · [`Bearer.Twins`](../lean/whose-necessity/Calibration.lean#L13) · [`Bearer.FiniteYes`](../lean/whose-necessity/Calibration.lean#L15) · [`Bearer.Calibrated`](../lean/whose-necessity/Calibration.lean#L21) · [`Bearer.finiteToStable`](../lean/whose-necessity/Calibration.lean#L77) · [`Bearer.licence`](../lean/whose-necessity/Calibration.lean#L86) · [`Bearer.noChangeRule`](../lean/whose-necessity/Stress.lean#L11) · [`Bearer.noDuplicateRule`](../lean/whose-necessity/Stress.lean#L23) · [`Bearer.noWitnessRule`](../lean/whose-necessity/Stress.lean#L48)

<a id="positive"></a>

### 7. The six conditions and Lemma 2

Six uses the restricted stock throughout. Ax3 combines membership with a positive judgement. At evaluates every property at one fixed pair. The final result covers a positive family of any size when the reference pair is actual.

[`Bearer.Elected`](../lean/whose-necessity/Scott.lean#L14) · [`Bearer.Six`](../lean/whose-necessity/Qualities.lean#L98) · [`Bearer.At`](../lean/whose-necessity/Instrument.lean#L29) · [`Bearer.fixedVote`](../lean/whose-necessity/Instrument.lean#L32) · [`Bearer.fixedBearer`](../lean/whose-necessity/Instrument.lean#L48) · [`Paper.collective`](../lean/whose-necessity/Paper.lean#L93)

<a id="bearer"></a>

### 8. Proposition 3

The proof starts from an individual with all admitted positives. If G is admitted, it is an essence. The conditional everyWorld adds admission and positivity of G. It discharges the assumption of a bearer via symmetry. Decides, used explicitly, supplies classical bivalence.

[`Bearer.Decides`](../lean/whose-necessity/Scott.lean#L9) · [`Paper.roleAcross`](../lean/whose-necessity/Paper.lean#L31) · [`Paper.roleEssence`](../lean/whose-necessity/Paper.lean#L47) · [`Paper.roleSupplied`](../lean/whose-necessity/Paper.lean#L54) · [`Paper.sameBearer`](../lean/whose-necessity/Paper.lean#L71) · [`Bearer.realisation`](../lean/whose-necessity/NoFavour.lean#L13) · [`Paper.everyWorld`](../lean/whose-necessity/Paper.lean#L64)

<a id="switch"></a>

### 9. Uniqueness and substitution

In Turn, Ada is A, Ben is B and Beacon is the bystander. False is Here, true is There. The predicate In excludes blue. The predicate Everyone admits all individuals as existing. Both satisfy the hypothesis on Holder in turns. Every local subset is represented, but a single rigid property naming A fails.

[`Paper.Turn`](../lean/whose-necessity/Paper.lean#L123) · [`Paper.In`](../lean/whose-necessity/Paper.lean#L128) · [`Paper.Holder`](../lean/whose-necessity/Paper.lean#L129) · [`Paper.Booth`](../lean/whose-necessity/Paper.lean#L130) · [`Paper.G`](../lean/whose-necessity/Paper.lean#L131) · [`Paper.turnG`](../lean/whose-necessity/Paper.lean#L136) · [`Paper.turns`](../lean/whose-necessity/Paper.lean#L161) · [`Paper.changingDomain`](../lean/whose-necessity/Paper.lean#L183) · [`Paper.constantDomain`](../lean/whose-necessity/Paper.lean#L193) · [`Paper.distinguish`](../lean/whose-necessity/Paper.lean#L143) · [`Paper.localPowerset`](../lean/whose-necessity/Paper.lean#L146) · [`Paper.noRigidName`](../lean/whose-necessity/Paper.lean#L156) · [`Paper.soleBearer`](../lean/whose-necessity/Paper.lean#L79)

<a id="ada"></a>

### 10. Proposition 4

Relay is linked. Loose exchanges only Ben’s Near and Far. The same positive function is used on every property in twoTables. Counts are preserved by an involution for each lamp. Combining the opposite verdicts with this equality proves the impossibility claim for counts. The Lean result noPrivateFormula separately treats sets of options.

[`Bearer.Relay`](../lean/whose-necessity/Indicators.lean#L36) · [`Bearer.Loose`](../lean/whose-necessity/Indicators.lean#L43) · [`Bearer.SameCounts`](../lean/whose-necessity/Indicators.lean#L11) · [`Bearer.counts`](../lean/whose-necessity/Indicators.lean#L50) · [`Bearer.comparison`](../lean/whose-necessity/Indicators.lean#L57) · [`Paper.Fixed`](../lean/whose-necessity/Paper.lean#L104) · [`Paper.twoTables`](../lean/whose-necessity/Paper.lean#L106) · [`Bearer.noSharedTrial`](../lean/whose-necessity/Indicators.lean#L100) · [`Bearer.noPrivateFormula`](../lean/whose-necessity/Indicators.lean#L111) · [`Bearer.twoWorlds`](../lean/whose-necessity/Minimal.lean#L47) · [`Bearer.colourSensor`](../lean/whose-necessity/Bench.lean#L117) · [`Bearer.identicalRanges`](../lean/whose-necessity/Minimal.lean#L9) · [`Bearer.protocols`](../lean/whose-necessity/Minimal.lean#L18)

<a id="scope"></a>

### 11. One space of possibilities

Standard holds the base fixed. The disjoint union with a common profile stock is Combined. Requiring its own N to be admitted fails, even though the separate components pass. Mark adds the initial verdict as a coordinate and one recomputation suffices on this frame.

[`Bearer.allTruths`](../lean/whose-necessity/Range.lean#L70) · [`Bearer.Standard`](../lean/whose-necessity/Range.lean#L81) · [`Bearer.diagonal`](../lean/whose-necessity/Range.lean#L84) · [`Bearer.portable`](../lean/whose-necessity/Range.lean#L88) · [`Bearer.commonBase`](../lean/whose-necessity/Range.lean#L98) · [`Bearer.Joint`](../lean/whose-necessity/Assembly.lean#L46) · [`Bearer.Within`](../lean/whose-necessity/Assembly.lean#L47) · [`Bearer.pooledIff`](../lean/whose-necessity/Assembly.lean#L67) · [`Bearer.combinedVotes`](../lean/whose-necessity/Assembly.lean#L86) · [`Bearer.failsTogether`](../lean/whose-necessity/Assembly.lean#L93) · [`Bearer.noSix`](../lean/whose-necessity/Assembly.lean#L100) · [`Bearer.Mark`](../lean/whose-necessity/Closure.lean#L39) · [`Bearer.once`](../lean/whose-necessity/Closure.lean#L48) · [`Bearer.onceClosed`](../lean/whose-necessity/Closure.lean#L59) · [`Bearer.leastPreserving`](../lean/whose-necessity/Closure.lean#L67) · [`Bearer.withoutNewVotes`](../lean/whose-necessity/Assembly.lean#L103)

<a id="comparison"></a>

### 12. Proposition 5

Alone rules out any rival actual match in the accessible worlds. Benchmark transfers the verdict from such a comparison case. Batch describes an alternative, simultaneous change of every current copy.

[`Bearer.Alone`](../lean/whose-necessity/Closure.lean#L13) · [`Bearer.isolation`](../lean/whose-necessity/Closure.lean#L29) · [`Bearer.MatchedCapacities`](../lean/whose-necessity/Closure.lean#L76) · [`Bearer.Benchmarks`](../lean/whose-necessity/Closure.lean#L77) · [`Bearer.PersonalVerdict`](../lean/whose-necessity/Closure.lean#L78) · [`Bearer.benchmark`](../lean/whose-necessity/Closure.lean#L80) · [`Bearer.Equipped`](../lean/whose-necessity/Closure.lean#L108) · [`Bearer.equippedPower`](../lean/whose-necessity/Closure.lean#L110) · [`Bearer.ExactMenu`](../lean/whose-necessity/Bench.lean#L52) · [`Bearer.Batch`](../lean/whose-necessity/Bench.lean#L56) · [`Bearer.batchVerdict`](../lean/whose-necessity/Bench.lean#L73) · [`Bearer.noBatch`](../lean/whose-necessity/Minimal.lean#L31)

<a id="glass"></a>

### 13. The stripe

Fittings has two clear ordinary lamps, two striped ordinary lamps and a pilot. The first Boolean denotes glass, the second distinguishes copies. Pressing once flips hue and preserves the glass. The formal proof treats every lamp at both worlds.

[`Bearer.Hue`](../lean/whose-necessity/Instrument.lean#L57) · [`Bearer.Filter`](../lean/whose-necessity/Instrument.lean#L61) · [`Bearer.Spectrum`](../lean/whose-necessity/Instrument.lean#L65) · [`Bearer.sharedFilter`](../lean/whose-necessity/Instrument.lean#L71) · [`Bearer.Glass`](../lean/whose-necessity/Instrument.lean#L66) · [`Bearer.sensors`](../lean/whose-necessity/Instrument.lean#L130) · [`Bearer.commonSwitch`](../lean/whose-necessity/Instrument.lean#L140) · [`Bearer.fixedInstallation`](../lean/whose-necessity/Instrument.lean#L103) · [`Bearer.filterLaw`](../lean/whose-necessity/Instrument.lean#L75) · [`Bearer.refineFlag`](../lean/whose-necessity/Instrument.lean#L11)

<a id="alternative"></a>

### 14. Koons’s alternative

Always asks about the same individual at all worlds in a universal space. IfPresent restricts to the worlds in which that individual exists. WithExistence demands existence and possession throughout. The exchange rejects the first and third rules on G. With blue marking absence the second rule preserves admission and positivity for every colour test.

[`Paper.Always`](../lean/whose-necessity/Paper.lean#L209) · [`Paper.IfPresent`](../lean/whose-necessity/Paper.lean#L212) · [`Paper.WithExistence`](../lean/whose-necessity/Paper.lean#L215) · [`Paper.fromBox`](../lean/whose-necessity/Paper.lean#L218) · [`Paper.fromStrong`](../lean/whose-necessity/Paper.lean#L224) · [`Paper.emptyBox`](../lean/whose-necessity/Paper.lean#L230) · [`Paper.failsPlain`](../lean/whose-necessity/Paper.lean#L237) · [`Paper.conditionalTest`](../lean/whose-necessity/Paper.lean#L246) · [`Paper.allConditional`](../lean/whose-necessity/Paper.lean#L270)

<a id="conclusion"></a>

### 15. Scope of the evidence

The formal results are conditional. No declaration asserts that the apparatus exhausts intrinsic properties, that any particular positivity judgement is metaphysically correct, or that a divine individual actually exists. The section on trial comparisons makes a proposal about which questions should count.
