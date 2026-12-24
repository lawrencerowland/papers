# Who is speaking? Proof guide

[Read the paper](paper.md) · [Download the PDF](paper.pdf) · [Declarations by module and line](../lean/who-is-speaking/declarations.tsv)

## What exactly have we established?

**If two statements always agree on whether someone can say them truthfully, do they have a speaker in common?** In [Table 1](paper.md#1-what-the-clerk-gets-right), Jo and Pat can say Jo’s words. Only Eli can say Eli’s. Both questions about *someone* get a yes.

Under the six premises and excluded middle, [`Cell.sameRooms` and `Cell.disjointSpeakers`](../lean/who-is-speaking/WhoseRoom.lean#L34-L46) establish the distinction for the two families of statements. The [Lean check](../lean/who-is-speaking/checks/Claim.lean) includes the five-person case so agreement cannot be explained away by two empty sets of speakers. Who actually spoke needs other evidence.

## Main declarations

Start with [`Cell.sameFive`](../lean/who-is-speaking/Standing.lean#L34). [`Speaker.fivePrices`](../lean/who-is-speaking/Speaker.lean#L118) compares the costs of depth and a name. The two general prices are [`Cell.exactRewrite`](../lean/who-is-speaking/NoExtraMarks.lean#L82) and [`Cell.exactBearer`](../lean/who-is-speaking/ChairPrice.lean#L56). [`Cell.sixDepthBound`](../lean/who-is-speaking/SixDepth.lean#L11) gives the population bound.

## Replay

Run from the repository root with Python 3.9 or newer and Lean 4.33.1 on the path. All imports come from the checked sources and Lean’s own distribution. The two papers share [IVBase](../lean/IVBase.lean).

```sh
python3 -B lean/replay.py who-is-speaking --fresh --controls
python3 -B who-is-speaking/finite_checks.py
```

The same commands work with Lean 4.8.0 after omitting `--fresh`. The verifier works in a temporary directory and alters only disposable copies.

Both versions checked 78 modules and 624 declarations including 409 theorems. Lean 4.33.1 also passed a fresh kernel replay. The reported axiom dependencies were confined to `propext` and `Quot.sound`. Where a classical case distinction is needed, excluded middle is an explicit hypothesis. The verifier checks the expected reports and rejects placeholders.

The separate finite checks accept 25,080 witness optima, 83,520 rewriting budgets and 6,270 tests of the three strict changes. Optimising within the displayed witness families cannot establish a bound for every formula. The Lean argument supplies that step. The negative checks rejected 29 alterations, including controls on the dependency audit.

The prices concern this language and its specified primitives. A guaranteed name changes which valuations are admissible. The argument concerns what someone could say truthfully. It makes no historical claim about who spoke.

## From the page to the proof

<a id="abstract"></a>

### 1. Start here

In sameFive, x gives the member’s conditions and y the bearer’s. The last two conjuncts are constructions. The preceding universal negative ranges over every allowance h. The companion result fivePrices keeps the same target while changing the permission to use a name.

[`Cell.sameFive`](../lean/who-is-speaking/Standing.lean#L34) · [`Speaker.fivePrices`](../lean/who-is-speaking/Speaker.lean#L118)

<a id="minute"></a>

### 2. The two sets of speakers

The two existential closures always agree. Their pointwise conjunction is never satisfiable. The same population thresholds therefore fail to characterise the set of speakers.

[`Cell.roomSpeakers`](../lean/who-is-speaking/WhoseRoom.lean#L19) · [`Cell.sameRooms`](../lean/who-is-speaking/WhoseRoom.lean#L34) · [`Cell.disjointSpeakers`](../lean/who-is-speaking/WhoseRoom.lean#L40) · [`Cell.sameBounds`](../lean/who-is-speaking/WhoseRoom.lean#L57) · [`Cell.whereYouStand`](../lean/who-is-speaking/Standing.lean#L11)

<a id="premises"></a>

### 3. The six premises

Ess requires possession and necessary entailment. The result forcedFrame converts a six-premise model to isolated worlds with actual inhabitants. Only four of the premises are needed for isolation.

[`TheoremIV.Model`](../lean/IVBase.lean#L7) · [`TheoremIV.Entails`](../lean/IVBase.lean#L14) · [`TheoremIV.G`](../lean/IVBase.lean#L17) · [`TheoremIV.Ess`](../lean/IVBase.lean#L19) · [`TheoremIV.NE`](../lean/IVBase.lean#L22) · [`TheoremIV.Ax1`](../lean/IVBase.lean#L25) · [`TheoremIV.Ax2a`](../lean/IVBase.lean#L26) · [`TheoremIV.Ax2b`](../lean/IVBase.lean#L27) · [`TheoremIV.Ax3`](../lean/IVBase.lean#L28) · [`TheoremIV.Ax4`](../lean/IVBase.lean#L29) · [`TheoremIV.B`](../lean/IVBase.lean#L30) · [`Cell.six`](../lean/who-is-speaking/AllFrames.lean#L38) · [`Cell.accessibleNE`](../lean/who-is-speaking/AllFrames.lean#L14) · [`Cell.sameWorld`](../lean/who-is-speaking/AllFrames.lean#L22) · [`Cell.isolate`](../lean/who-is-speaking/AllFrames.lean#L31) · [`Cell.forcedFrame`](../lean/who-is-speaking/AllFrames.lean#L41)

<a id="language"></a>

### 4. Truth at one subject

The interpretation is the starting point. In the isolated model, hereEss gives uniqueness at an actual holder. The positivity rule on a finite actual population picks a singleton.

[`Plan.Phrase`](../lean/who-is-speaking/Language.lean#L10) · [`Plan.interpret`](../lean/who-is-speaking/Language.lean#L22) · [`Plan.hereExact`](../lean/who-is-speaking/Here.lean#L67) · [`Plan.acceptsHere`](../lean/who-is-speaking/Here.lean#L24) · [`Plan.makeHere`](../lean/who-is-speaking/Here.lean#L50) · [`Cell.finiteDecides`](../lean/who-is-speaking/Small.lean#L8) · [`Plan.hereBearer`](../lean/who-is-speaking/Here.lean#L70) · [`Cell.hereEss`](../lean/who-is-speaking/Table.lean#L90) · [`Cell.toLocal`](../lean/who-is-speaking/Thin.lean#L53)

<a id="leaving"></a>

### 5. Removing Sam

cost is the sum of exCost and essCost. The depth counts positive and can as well. The equivalence withoutExists compares rooms that agree through depth one at a repeated starting type.

[`Cell.exCost`](../lean/who-is-speaking/Upper.lean#L9) · [`Cell.essCost`](../lean/who-is-speaking/OnlyEssences.lean#L9) · [`Cell.cost`](../lean/who-is-speaking/Requests.lean#L51) · [`Cell.sumCost`](../lean/who-is-speaking/Upper.lean#L15) · [`Cell.depth`](../lean/who-is-speaking/Depth.lean#L10) · [`Cell.withoutExists`](../lean/who-is-speaking/BlindSpot.lean#L11) · [`Cell.unseenSecond`](../lean/who-is-speaking/BlindSpot.lean#L35) · [`Cell.noTrade`](../lean/who-is-speaking/Rewrite.lean#L49) · [`Cell.fiveRewrite`](../lean/who-is-speaking/Rewrite.lean#L54)

<a id="name"></a>

### 6. A name for Jo

markedSame restricts valuations at a starting point. Atom 0 records the pin. Atom 1 is held by that point alone. The general test needs the further premise that F fails at the initial subject.

[`Speaker.markedSame`](../lean/who-is-speaking/Speaker.lean#L34) · [`Speaker.namedTest`](../lean/who-is-speaking/Speaker.lean#L9) · [`Speaker.namedJo`](../lean/who-is-speaking/Speaker.lean#L39) · [`Speaker.namedWords`](../lean/who-is-speaking/Speaker.lean#L42) · [`Speaker.namedBill`](../lean/who-is-speaking/Speaker.lean#L51)

<a id="record"></a>

### 7. The depth reduction

The legal record keeps a type chosen by the ultrafilter. The argument does not need a finite population. The final two statements are for arbitrary models satisfying the six premises.

[`Cell.picksCode`](../lean/who-is-speaking/Signatures.lean#L41) · [`Cell.legalChart`](../lean/who-is-speaking/Legal.lean#L39) · [`Cell.codeTruth`](../lean/who-is-speaking/Signatures.lean#L63) · [`Cell.flatIff`](../lean/who-is-speaking/Depth.lean#L95) · [`Cell.secondIff`](../lean/who-is-speaking/Checks.lean#L80) · [`Cell.normal`](../lean/who-is-speaking/Normal.lean#L80) · [`Cell.anyTwo`](../lean/who-is-speaking/Anywhere.lean#L39) · [`Cell.anyNeedTwo`](../lean/who-is-speaking/Anywhere.lean#L49)

<a id="family"></a>

### 8. Requiring one or two

The source numbers the member’s remote requirements by a and the bearer’s total requirements by a + 1. The second parameter of requireAll and census allocates direct existential calls.

[`Cell.paint`](../lean/who-is-speaking/Palette.lean#L61) · [`Cell.need`](../lean/who-is-speaking/Insist.lean#L10) · [`Cell.call`](../lean/who-is-speaking/Insist.lean#L13) · [`Cell.requireAll`](../lean/who-is-speaking/Insist.lean#L16) · [`Cell.listMeaning`](../lean/who-is-speaking/Insist.lean#L92) · [`Cell.census`](../lean/who-is-speaking/BearerCalls.lean#L13) · [`Cell.censusReads`](../lean/who-is-speaking/BearerCalls.lean#L24) · [`Cell.exactRequest`](../lean/who-is-speaking/Bill.lean#L97) · [`Cell.censusMinimum`](../lean/who-is-speaking/BearerCount.lean#L14) · [`Cell.censusPossible`](../lean/who-is-speaking/BearerCount.lean#L7)

<a id="prices"></a>

### 9. Two exact prices

The definition synonymous uses every actual subject. expressible permits arbitrary extra marks, and methodFree allows the direct calls in the target to be redistributed. price supplies the extra depth condition for the member.

[`Cell.synonymous`](../lean/who-is-speaking/Anywhere.lean#L34) · [`Cell.expressible`](../lean/who-is-speaking/NoExtraMarks.lean#L69) · [`Cell.methodFree`](../lean/who-is-speaking/SixDepth.lean#L44) · [`Cell.sameCensus`](../lean/who-is-speaking/AtBearer.lean#L10) · [`Cell.price`](../lean/who-is-speaking/Rewrite.lean#L11) · [`Cell.exactRewrite`](../lean/who-is-speaking/NoExtraMarks.lean#L82) · [`Cell.exactBearer`](../lean/who-is-speaking/ChairPrice.lean#L56)

<a id="grouping"></a>

### 10. The grouped test

In pooled, p is the number of individual direct requests. A single additional existential excludes all the remaining singletons. There is also a charge for the separate presence requirements.

[`Cell.blockAt`](../lean/who-is-speaking/Together.lean#L29) · [`Cell.batchReads`](../lean/who-is-speaking/Together.lean#L46) · [`Cell.pooled`](../lean/who-is-speaking/Together.lean#L67) · [`Cell.pooledMeans`](../lean/who-is-speaking/Together.lean#L70) · [`Cell.pooledBuild`](../lean/who-is-speaking/Construct.lean#L28) · [`Cell.pooledExample`](../lean/who-is-speaking/Rewrite.lean#L68)

<a id="bound"></a>

### 11. The sharp population bound

allowance is Table 7. In sixDepthBound the first clause supplies a uniform upper bound. The second provides a formula that reaches it. The remaining statements locate the jumps between consecutive layers.

[`Cell.atSize`](../lean/who-is-speaking/AllFrames.lean#L57) · [`Cell.allowance`](../lean/who-is-speaking/DepthUpper.lean#L9) · [`Cell.fits`](../lean/who-is-speaking/DepthUpper.lean#L16) · [`Cell.sixDepthBound`](../lean/who-is-speaking/SixDepth.lean#L11) · [`Cell.firstLayer`](../lean/who-is-speaking/Steps.lean#L18) · [`Cell.secondLayer`](../lean/who-is-speaking/Steps.lean#L90) · [`Cell.jumpLimit`](../lean/who-is-speaking/Steps.lean#L123) · [`Cell.largeJump`](../lean/who-is-speaking/Steps.lean#L111) · [`Cell.thirdLayer`](../lean/who-is-speaking/LastStep.lean#L45) · [`Cell.fourFive`](../lean/who-is-speaking/LastStep.lean#L61)

<a id="repair"></a>

### 12. Shrinking a room

Each occurrence makes a request using the holders of its argument in the original room. postpone chooses a failing request. shrink verifies the final answers by induction. The last two bounds use the finite type record.

[`Cell.needed`](../lean/who-is-speaking/Requests.lean#L43) · [`Cell.bill`](../lean/who-is-speaking/Requests.lean#L57) · [`Cell.permitted`](../lean/who-is-speaking/Requests.lean#L65) · [`Cell.postpone`](../lean/who-is-speaking/Repair.lean#L29) · [`Cell.shrink`](../lean/who-is-speaking/Thin.lean#L12) · [`Cell.thin`](../lean/who-is-speaking/Thin.lean#L44) · [`Cell.linear`](../lean/who-is-speaking/Linear.lean#L56) · [`Cell.countBound`](../lean/who-is-speaking/Joint.lean#L43) · [`Cell.smallOfPoint`](../lean/who-is-speaking/Small.lean#L68) · [`Cell.jointUpper`](../lean/who-is-speaking/Upper.lean#L40)

<a id="saving"></a>

### 13. A spare seat

An idle request can be skipped. The alternative is a formula whose existential tests succeed and whose essence tests fail on the chosen record. At two layers the witnesses then need at most one additional representative each.

[`Cell.idle`](../lean/who-is-speaking/Savings.lean#L12) · [`Cell.active`](../lean/who-is-speaking/Active.lean#L9) · [`Cell.cheaper`](../lean/who-is-speaking/Savings.lean#L48) · [`Cell.savingOrActive`](../lean/who-is-speaking/Active.lean#L54) · [`Cell.onceUpper`](../lean/who-is-speaking/Room.lean#L64) · [`Cell.repeatStart`](../lean/who-is-speaking/StartTwice.lean#L44) · [`Cell.oneUpper`](../lean/who-is-speaking/DepthUpper.lean#L29) · [`Cell.innerMatch`](../lean/who-is-speaking/SecondLook.lean#L11) · [`Cell.outerMatch`](../lean/who-is-speaking/SecondLook.lean#L19) · [`Cell.repeatWitnesses`](../lean/who-is-speaking/SecondLook.lean#L42) · [`Cell.twoUpper`](../lean/who-is-speaking/DepthUpper.lean#L56) · [`Cell.depthUpper`](../lean/who-is-speaking/DepthUpper.lean#L74)

<a id="witnesses"></a>

### 14. A witness for each allowance

Read the lower bounds by depth. The matching upper and lower bounds are assembled in depthBound. allBudgets characterises every adequate cap N.

[`Cell.zeroLower`](../lean/who-is-speaking/Starts.lean#L10) · [`Cell.ordinaryLower`](../lean/who-is-speaking/Early.lean#L51) · [`Cell.singleCalls`](../lean/who-is-speaking/BearerCount.lean#L63) · [`Cell.oneLower`](../lean/who-is-speaking/ExactDepth.lean#L9) · [`Cell.doubleCalls`](../lean/who-is-speaking/BearerCount.lean#L70) · [`Cell.twoLower`](../lean/who-is-speaking/ExactDepth.lean#L22) · [`Cell.directBuild`](../lean/who-is-speaking/Construct.lean#L15) · [`Cell.depthLower`](../lean/who-is-speaking/ExactDepth.lean#L30) · [`Cell.depthBound`](../lean/who-is-speaking/ExactDepth.lean#L37) · [`Cell.allBudgets`](../lean/who-is-speaking/ExactDepth.lean#L44)

<a id="cheaper"></a>

### 15. Why three signs remain necessary

The first group removes fresh marks with arbitrary valuations. The final three results protect a promised speaker mark under restriction. In markedBound the target uses just the first m marks and mark m is reserved for the initial subject.

[`Cell.clipMeaning`](../lean/who-is-speaking/NoExtraMarks.lean#L47) · [`Cell.clipCost`](../lean/who-is-speaking/NoExtraMarks.lean#L22) · [`Cell.clipSame`](../lean/who-is-speaking/NoExtraMarks.lean#L61) · [`Cell.noBenefit`](../lean/who-is-speaking/NoExtraMarks.lean#L72) · [`Cell.requiredCost`](../lean/who-is-speaking/Extension.lean#L27) · [`Cell.requiredEss`](../lean/who-is-speaking/SpareMarks.lean#L26) · [`Cell.bearerCost`](../lean/who-is-speaking/ChairPrice.lean#L15) · [`Cell.bearerEss`](../lean/who-is-speaking/AtBearer.lean#L58) · [`Speaker.markedBound`](../lean/who-is-speaking/Speaker.lean#L56) · [`Speaker.markedMinimum`](../lean/who-is-speaking/Speaker.lean#L98) · [`Speaker.namedPrice`](../lean/who-is-speaking/Speaker.lean#L104)

<a id="layers"></a>

### 16. Why the surcharge is strict

Agreement through one layer is nearIff. The one-layer lower bounds and the strict inequality combine with the absence-of-existentials result to prove rewritePrice.

[`Cell.near`](../lean/who-is-speaking/Once.lean#L7) · [`Cell.nearIff`](../lean/who-is-speaking/Once.lean#L70) · [`Cell.needsLayer`](../lean/who-is-speaking/DirectOnly.lean#L61) · [`Cell.oneNeeds`](../lean/who-is-speaking/DirectOnly.lean#L34) · [`Cell.bearerNesting`](../lean/who-is-speaking/ChairPrice.lean#L25) · [`Cell.surcharge`](../lean/who-is-speaking/SpareMarks.lean#L39) · [`Cell.rewritePrice`](../lean/who-is-speaking/Rewrite.lean#L17)

<a id="neighbours"></a>

### 17. Comparing operator systems

These are the two local semantic clauses used in the displayed equivalences. The comparison to earlier publications is a reading of the cited texts. The two translations are written out in the paper.

[`Cell.someoneStep`](../lean/who-is-speaking/Table.lean#L59) · [`Cell.essenceStep`](../lean/who-is-speaking/Table.lean#L69)

<a id="conclusion"></a>

### 18. Scope of the result

The closure theorem concerns truth somewhere in a room. The philosophical reading about a clerk, attribution and belief is an interpretation. Lean has no predicate here for a historical act of speaking.

[`Cell.forgetSpeaker`](../lean/who-is-speaking/WhoseRoom.lean#L49)
