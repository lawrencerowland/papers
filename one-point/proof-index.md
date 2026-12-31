# One point would do · Proof index

[Paper](paper.md) · [Mathematical proofs](proofs.md) · [Verification](verification.md) · [Lean replay](lean/)

This index follows 376 references to 294 different named theorems, plus four definitions or library references. Each declaration links to its source line. The links in the last column lead back to the passage using it. Matching a name is a navigation check. The fit between a theorem and its interpretation needs separate review.

## Start with a question

**[Does a diary pass?](paper.md#moving)** The set may return on different dates from the close encounters. A different mark may help each time. [Proof](proofs.md#k3) · [`near_open`](lean/src/MovingCore.lean#L21), [`shape_clopen`](lean/src/ShapeTest.lean#L27).

**[What difference does a boundary make?](paper.md#doorway)** One open doorway allows all five patterns. For a clopen doorway the four answers agree. [Proof](proofs.md#five-rows) · [`two_controls`](lean/src/SecondComplete.lean#L84), [`three_clopen_tests`](lean/src/ProximityAndChains.lean#L48).

**[Can one mark succeed where a pair fails?](paper.md#s4)** A single carrying mark on the edge suffices for the diary. A carrying pair in the closure need not suffice. [Proof](proofs.md#f5) · [`one_in_closure`](lean/src/ApproachingMarks.lean#L44), [`two_boundary`](lean/src/ClopenContrast.lean#L60).

**[When is everyone indispensable?](paper.md#pairs)** Start with a working finite team. Test each friend against the start and each pair against one another. [Proof](proofs.md#c3) · [`finite_pair_test`](lean/src/PairCriterion.lean#L41), [`compact_pair_test`](lean/src/PairOnPanel.lean#L48).

**[Can an adviser narrow the choice?](paper.md#s3)** One point always works, yet every adviser on the list may have to allow every colour. [Proof](proofs.md#b3) · [`report_copy`](lean/src/FreeRoot.lean#L41).

**[How many changes matter?](paper.md#pinholes)** Countably many changes preserve all minimal entering plans when both targets stay open in an infinite minimal system. [Proof](proofs.md#h5) · [`same_minimal`](lean/src/NoSmallChange.lean#L57).

**[Can a different person miss out every day?](paper.md#missing)** At each otherwise successful return of a minimal team in this example, exactly one mark is lost. Nobody is lost twice. [Proof](proofs.md#i4) · [`one_match`](lean/src/OneMatch.lean#L10).

**[Can a survey detect the change?](paper.md#survey)** The exceptional set is chosen after the protocol and before its random draw. [Proof](proofs.md#i5) · [`whole_family`](lean/src/AllSettingsSurvey.lean#L33).

**[Does one extra bit help?](paper.md#s8)** A sparse timetable can tolerate a fixed margin below half in sufficiently long initial stretches. The every-prefix counterexample is a counting deduction. [Proof](proofs.md#j2) · [`arbitrarily_sparse`](lean/src/EventualRecovery.lean#L36), [`no_margin`](lean/src/NoMargin.lean#L60).

**[Can we calculate the answer?](paper.md#s9)** For an automatic tape one finite computation lists the minimal plans. [Proof](proofs.md#l3) · [`table_plans`](lean/src/TablePlans.lean#L41), [`gap_states`](lean/src/SixNeeded.lean#L75).

**[What stays open?](paper.md#theorem-7b)** The result for all regular open subtargets of the lamp concerns starts on the panel. The general case remains open here. [Proof](proofs.md#f7) · [`panel_regular`](lean/src/PanelInterior.lean#L70).

## All statements

The paper uses § numbers and the companion uses letters. In the code `Blue.central` means dynamically central syndetic. Prices indexed from zero often count one more mark than the index. See [the two expanded types and a separating example](lean/Claim.lean) for the extra checks made for publication.

### Definitions and library notation

| Declaration | Lean source | Text |
| --- | --- | --- |
| `Blue.central` | [Visits.lean · 19](lean/src/Visits.lean#L19) | [K1](proofs.md#proof-164) |
| `Lens.challenge` | [Hue.lean · 82](lean/src/Hue.lean#L82) | [D1](proofs.md#proof-43) |
| `Lens.usesReports` | [AllSettingsSurvey.lean · 11](lean/src/AllSettingsSurvey.lean#L11) | [I5](proofs.md#proof-148) |
| `Nat.unpair` | [Pairing.lean · 43](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Data/Nat/Pairing.lean#L43) | [K5](proofs.md#proof-185) |

### A to B

| Declaration | Lean source | Text |
| --- | --- | --- |
| `Lens.above_visits` | [LandingTrace.lean · 58](lean/src/LandingTrace.lean#L58) | [H2](proofs.md#proof-117) |
| `Lens.accidental_dense` | [AllAnswers.lean · 41](lean/src/AllAnswers.lean#L41) | [§6](paper.md#main-133) · [G1](proofs.md#proof-107) |
| `Lens.actual_resolution` | [ExactEntries.lean · 22](lean/src/ExactEntries.lean#L22) | [§7](paper.md#main-167) · [H2](proofs.md#proof-117) |
| `Lens.algebraic_equiv` | [AlgebraicReturns.lean · 36](lean/src/AlgebraicReturns.lean#L36) | [K1](proofs.md#proof-164) |
| `Lens.alike` | [LensView.lean · 25](lean/src/LensView.lean#L25) | [D2](proofs.md#proof-53) |
| `Lens.all_bounds` | [AllReadings.lean · 40](lean/src/AllReadings.lean#L40) | [G2](proofs.md#proof-109) |
| `Lens.all_delays` | [ManyObservers.lean · 32](lean/src/ManyObservers.lean#L32) | [A4](proofs.md#proof-11) |
| `Lens.all_lit` | [TapeDiary.lean · 48](lean/src/TapeDiary.lean#L48) | [D3](proofs.md#proof-57) |
| `Lens.all_minimal` | [AllMinimal.lean · 47](lean/src/AllMinimal.lean#L47) | [§2](paper.md#main-40) · [E3](proofs.md#proof-73) |
| `Lens.all_phases` | [ManyObservers.lean · 16](lean/src/ManyObservers.lean#L16) | [A4](proofs.md#proof-11) |
| `Lens.all_recorded` | [ChangingMaps.lean · 28](lean/src/ChangingMaps.lean#L28) | [B1](proofs.md#proof-20) · [F6](proofs.md#f6) |
| `Lens.all_scripts` | [ScoringBorel.lean · 40](lean/src/ScoringBorel.lean#L40) | [B3](proofs.md#b3) |
| `Lens.all_settings_survey` | [AllSettingsSurvey.lean · 15](lean/src/AllSettingsSurvey.lean#L15) | [§7](paper.md#main-167) · [I5](proofs.md#proof-149) |
| `Lens.always_scored` | [TwoScores.lean · 42](lean/src/TwoScores.lean#L42) | [B3](proofs.md#b3) |
| `Lens.always_wrong` | [Predictions.lean · 29](lean/src/Predictions.lean#L29) | [§3](paper.md#main-72) |
| `Lens.analytic_dates` | [AnalyticDates.lean · 10](lean/src/AnalyticDates.lean#L10) | [B1](proofs.md#proof-20) · [F6](proofs.md#f6) |
| `Lens.answer_day` | [AllAnswers.lean · 21](lean/src/AllAnswers.lean#L21) | [§6](paper.md#main-133) · [G1](proofs.md#proof-107) |
| `Lens.answer_lower` | [AllAnswers.lean · 33](lean/src/AllAnswers.lean#L33) | [§6](paper.md#main-133) · [G1](proofs.md#proof-107) |
| `Lens.anywhere_bound` | [Anywhere.lean · 36](lean/src/Anywhere.lean#L36) | [§9](paper.md#main-192) · [L2](proofs.md#proof-209) |
| `Lens.approach_success` | [ApproachingMarks.lean · 22](lean/src/ApproachingMarks.lean#L22) | [§4](paper.md#main-87) |
| `Lens.arbitrarily_sparse` | [EventualRecovery.lean · 36](lean/src/EventualRecovery.lean#L36) | [§8](paper.md#main-176) · [J2](proofs.md#proof-156) |
| `Lens.assigned_test` | [SharedTolerance.lean · 32](lean/src/SharedTolerance.lean#L32) | [K2](proofs.md#proof-166) |
| `Lens.at_least_linear` | [SmallRecord.lean · 30](lean/src/SmallRecord.lean#L30) | [K9](proofs.md#proof-200) |
| `Lens.avoid_list` | [AvoidListed.lean · 29](lean/src/AvoidListed.lean#L29) | [H3](proofs.md#proof-120) |
| `Lens.back_to_source` | [AllReadings.lean · 11](lean/src/AllReadings.lean#L11) | [G2](proofs.md#proof-109) |
| `Lens.bank_injective` | [BankReadback.lean · 22](lean/src/BankReadback.lean#L22) | [E4](proofs.md#proof-77) |
| `Lens.basic_order` | [SelectedTests.lean · 48](lean/src/SelectedTests.lean#L48) | [§5](paper.md#main-116) |
| `Lens.before_survey` | [SecondProgramme.lean · 51](lean/src/SecondProgramme.lean#L51) | [I3](proofs.md#proof-141) |
| `Lens.Bits5.example_five` | [Binary5.lean · 52](lean/src/Binary5.lean#L52) | [§9](paper.md#main-192) · [L6](proofs.md#proof-233) |
| `Lens.Bits6.example_six` | [Binary6.lean · 98](lean/src/Binary6.lean#L98) | [§9](paper.md#main-192) · [L6](proofs.md#proof-233) |
| `Lens.blocked_high` | [WrongBranch.lean · 56](lean/src/WrongBranch.lean#L56) | [I3](proofs.md#proof-141) |
| `Blue.central_complete` | [Complete.lean · 113](lean/src/Complete.lean#L113) | [I5](proofs.md#i5) |
| `Lens.board_skips` | [UniqueAppointment.lean · 64](lean/src/UniqueAppointment.lean#L64) | [I1](proofs.md#proof-135) |
| `Lens.board_tail` | [AfterReset.lean · 35](lean/src/AfterReset.lean#L35) | [I1](proofs.md#i1) |
| `Lens.branch_face` | [BranchLists.lean · 31](lean/src/BranchLists.lean#L31) | [I3](proofs.md#proof-141) |

### C to D

| Declaration | Lean source | Text |
| --- | --- | --- |
| `Lens.calm_anchor` | [CalmAnchor.lean · 10](lean/src/CalmAnchor.lean#L10) | [F7](proofs.md#proof-103) |
| `Lens.calm_ideal` | [NeutralIdeal.lean · 13](lean/src/NeutralIdeal.lean#L13) | [F7](proofs.md#proof-103) |
| `Lens.cannot_shift` | [ChildDelays.lean · 40](lean/src/ChildDelays.lean#L40) | [D4](proofs.md#proof-61) |
| `Lens.central_seed` | [DateBands.lean · 32](lean/src/DateBands.lean#L32) | [F1](proofs.md#f1) |
| `Lens.check_columns` | [CheckReader.lean · 23](lean/src/CheckReader.lean#L23) | [L6](proofs.md#proof-233) |
| `Lens.check_sides` | [CheckReader.lean · 46](lean/src/CheckReader.lean#L46) | [L6](proofs.md#proof-233) |
| `Chorus.multiples` | [AllCarried.lean · 34](lean/src/AllCarried.lean#L34) | [C1](proofs.md#proof-31) |
| `Chorus.original` | [OpenTargets.lean · 86](lean/src/OpenTargets.lean#L86) | [K3](proofs.md#proof-172) |
| `Lens.clopen_profile` | [ClopenContrast.lean · 23](lean/src/ClopenContrast.lean#L23) | [§4](paper.md#main-87) · [F5](proofs.md#proof-97) |
| `Lens.closed_arrivals` | [ClosedArrivals.lean · 24](lean/src/ClosedArrivals.lean#L24) | [F1](proofs.md#proof-81) |
| `Lens.closed_marks` | [AnalyticMarks.lean · 10](lean/src/AnalyticMarks.lean#L10) | [B1](proofs.md#proof-20) |
| `Lens.closure_equiv` | [ClosureInAnySize.lean · 36](lean/src/ClosureInAnySize.lean#L36) | [K1](proofs.md#proof-164) |
| `Lens.closure_required` | [ApproachingMarks.lean · 52](lean/src/ApproachingMarks.lean#L52) | [A4](proofs.md#a4) |
| `Lens.column_mul` | [ColumnProduct.lean · 11](lean/src/ColumnProduct.lean#L11) | [L4](proofs.md#proof-220) |
| `Lens.common_uniform` | [CommonTape.lean · 9](lean/src/CommonTape.lean#L9) | [A5](proofs.md#proof-15) |
| `Lens.compact_analytic` | [CompactAnalytic.lean · 30](lean/src/CompactAnalytic.lean#L30) | [B1](proofs.md#proof-20) · [F6](proofs.md#f6) |
| `Lens.compact_pair_test` | [PairOnPanel.lean · 48](lean/src/PairOnPanel.lean#L48) | [§2](paper.md#main-62) · [E1](proofs.md#proof-67) |
| `Lens.comparable` | [SecondComplete.lean · 76](lean/src/SecondComplete.lean#L76) | [I2](proofs.md#proof-137) |
| `Lens.complete_records` | [DistinctDials.lean · 48](lean/src/DistinctDials.lean#L48) | [§4](paper.md#main-105) |
| `Lens.copy_hue` | [CopyHue.lean · 11](lean/src/CopyHue.lean#L11) | [D2](proofs.md#proof-53) |
| `Lens.copy_sections` | [MovingMarks.lean · 12](lean/src/MovingMarks.lean#L12) | [H5](proofs.md#proof-129) |
| `Lens.count_marks` | [CostBound.lean · 17](lean/src/CostBound.lean#L17) | [G3](proofs.md#proof-111) |
| `Lens.count_windows` | [PinComplexity.lean · 25](lean/src/PinComplexity.lean#L25) | [K9](proofs.md#proof-200) |
| `Lens.countable_twins` | [CountableTwins.lean · 9](lean/src/CountableTwins.lean#L9) | [§2](paper.md#main-62) · [C4](proofs.md#proof-40) |
| `Lens.covers_row` | [RowWords.lean · 40](lean/src/RowWords.lean#L40) | [L4](proofs.md#proof-220) |
| `Lens.cut_entry` | [FirstDoor.lean · 31](lean/src/FirstDoor.lean#L31) | [F1](proofs.md#proof-84) |
| `Lens.delete_either` | [DeleteOne.lean · 27](lean/src/DeleteOne.lean#L27) | [§2](paper.md#main-62) · [C3](proofs.md#proof-36) |
| `Lens.dense_tails` | [JoinedTails.lean · 55](lean/src/JoinedTails.lean#L55) | [A5](proofs.md#proof-15) |
| `Lens.depends` | [TapeDays.lean · 46](lean/src/TapeDays.lean#L46) | [J1](proofs.md#proof-152) |
| `Lens.dial_open` | [MovingDial.lean · 76](lean/src/MovingDial.lean#L76) | [F3](proofs.md#proof-89) |
| `Lens.different_observations` | [DifferentRecords.lean · 36](lean/src/DifferentRecords.lean#L36) | [§9](paper.md#main-192) · [L2](proofs.md#proof-209) |
| `Lens.disagreement` | [ObservationTest.lean · 25](lean/src/ObservationTest.lean#L25) | [J1](proofs.md#proof-152) |
| `Lens.distal_projection` | [SmallImages.lean · 62](lean/src/SmallImages.lean#L62) | [C3](proofs.md#proof-37) |
| `Lens.distal_subplans` | [DeleteOne.lean · 38](lean/src/DeleteOne.lean#L38) | [§2](paper.md#main-62) · [C3](proofs.md#proof-36) |
| `Lens.distinctive_family` | [DifferentStarts.lean · 47](lean/src/DifferentStarts.lean#L47) | [§3](paper.md#main-72) · [B3](proofs.md#b3) |
| `Lens.dress_mend` | [RowMenu.lean · 69](lean/src/RowMenu.lean#L69) | [K6](proofs.md#proof-190) |

### E to H

| Declaration | Lean source | Text |
| --- | --- | --- |
| `Lens.edge_witness` | [ClosedArrivals.lean · 41](lean/src/ClosedArrivals.lean#L41) | [F1](proofs.md#proof-81) |
| `Lens.endless_marks` | [CostBound.lean · 27](lean/src/CostBound.lean#L27) | [G3](proofs.md#proof-111) |
| `Lens.enters_dial` | [LayerEntries.lean · 22](lean/src/LayerEntries.lean#L22) | [F4](proofs.md#proof-91) |
| `Lens.entry_analytic` | [EntryAnalytic.lean · 24](lean/src/EntryAnalytic.lean#L24) | [B1](proofs.md#proof-20) · [F6](proofs.md#f6) |
| `Lens.entry_forces` | [MinimalEntry.lean · 34](lean/src/MinimalEntry.lean#L34) | [F2](proofs.md#proof-86) |
| `Lens.entry_order` | [EntryRules.lean · 23](lean/src/EntryRules.lean#L23) | [H2](proofs.md#proof-117) |
| `Lens.entry_shape` | [ShapeRecurrence.lean · 30](lean/src/ShapeRecurrence.lean#L30) | [H5](proofs.md#proof-129) |
| `Lens.escorts_by_left` | [EveryView.lean · 35](lean/src/EveryView.lean#L35) | [K2](proofs.md#proof-166) |
| `Lens.escorts_left` | [EveryView.lean · 26](lean/src/EveryView.lean#L26) | [K2](proofs.md#proof-166) |
| `Lens.essential_by_pairs` | [IdempotentLanding.lean · 34](lean/src/IdempotentLanding.lean#L34) | [C3](proofs.md#proof-36) |
| `Lens.eventually_twin` | [LensCouple.lean · 66](lean/src/LensCouple.lean#L66) | [E1](proofs.md#proof-66) |
| `Lens.every_badge` | [DemandedBadges.lean · 62](lean/src/DemandedBadges.lean#L62) | [K7](proofs.md#proof-192) |
| `Lens.every_half` | [HalfSharp.lean · 60](lean/src/HalfSharp.lean#L60) | [§9](paper.md#main-192) · [L5](proofs.md#proof-225) |
| `Lens.every_left_of_right` | [OpenStrong.lean · 14](lean/src/OpenStrong.lean#L14) | [K1](proofs.md#proof-164) |
| `Lens.every_pin` | [NecessaryLimit.lean · 8](lean/src/NecessaryLimit.lean#L8) | [K7](proofs.md#proof-192) |
| `Lens.every_restriction` | [FixedBoundary.lean · 57](lean/src/FixedBoundary.lean#L57) | [§4](paper.md#main-105) · [F3](proofs.md#proof-89) |
| `Lens.exact_branch` | [OneExtra.lean · 25](lean/src/OneExtra.lean#L25) | [E4](proofs.md#proof-77) |
| `Lens.exact_clock` | [ExactClock.lean · 33](lean/src/ExactClock.lean#L33) | [D4](proofs.md#proof-61) |
| `Lens.exact_mark` | [OnePrivateMark.lean · 35](lean/src/OnePrivateMark.lean#L35) | [J1](proofs.md#proof-153) |
| `Lens.exact_survey` | [ExactSurvey.lean · 13](lean/src/ExactSurvey.lean#L13) | [§6](paper.md#main-133) · [G3](proofs.md#proof-111) |
| `Lens.exactly_second` | [SecondComplete.lean · 59](lean/src/SecondComplete.lean#L59) | [I3](proofs.md#proof-141) |
| `Lens.exception_small` | [ExceptionalPatch.lean · 18](lean/src/ExceptionalPatch.lean#L18) | [§6](paper.md#main-133) · [G1](proofs.md#proof-106) |
| `Lens.exclusive` | [FaithfulInputs.lean · 15](lean/src/FaithfulInputs.lean#L15) | [E4](proofs.md#proof-77) |
| `Lens.finite_down` | [FiniteFactor.lean · 38](lean/src/FiniteFactor.lean#L38) | [H2](proofs.md#h2) |
| `Lens.finite_inner_set` | [FromInside.lean · 47](lean/src/FromInside.lean#L47) | [K4](proofs.md#proof-177) |
| `Lens.finite_inside_iff` | [InspectionsAndPrice.lean · 24](lean/src/InspectionsAndPrice.lean#L24) | [K4](proofs.md#proof-177) |
| `Lens.finite_landing` | [FiniteLanding.lean · 25](lean/src/FiniteLanding.lean#L25) | [C2](proofs.md#proof-34) |
| `Lens.finite_models` | [FiniteFactor.lean · 47](lean/src/FiniteFactor.lean#L47) | [H2](proofs.md#h2) |
| `Lens.finite_pair_test` | [PairCriterion.lean · 41](lean/src/PairCriterion.lean#L41) | [§2](paper.md#main-62) · [C3](proofs.md#proof-36) |
| `Lens.first_door` | [FirstDoor.lean · 35](lean/src/FirstDoor.lean#L35) | [§7](paper.md#main-167) · [F1](proofs.md#proof-84) |
| `Lens.fixed_boundary` | [FixedBoundary.lean · 25](lean/src/FixedBoundary.lean#L25) | [F3](proofs.md#proof-89) |
| `Lens.fixed_experiment` | [FixedExperiment.lean · 17](lean/src/FixedExperiment.lean#L17) | [§7](paper.md#main-167) · [I5](proofs.md#i5) |
| `Lens.fixed_section` | [DoubleTransfer.lean · 49](lean/src/DoubleTransfer.lean#L49) | [E3](proofs.md#proof-73) |
| `Lens.fixes_changes` | [TailRecurrence.lean · 20](lean/src/TailRecurrence.lean#L20) | [K10](proofs.md#proof-202) |
| `Lens.foil_borel` | [Predictions.lean · 55](lean/src/Predictions.lean#L55) | [§3](paper.md#main-72) |
| `Lens.force_copy` | [FreeRoot.lean · 23](lean/src/FreeRoot.lean#L23) | [B3](proofs.md#b3) |
| `Lens.forced_branch` | [WrongBranch.lean · 84](lean/src/WrongBranch.lean#L84) | [I3](proofs.md#proof-141) |
| `Lens.forced_distal` | [ForcedDistal.lean · 13](lean/src/ForcedDistal.lean#L13) | [§2](paper.md#main-62) · [K7](proofs.md#proof-192) |
| `Lens.forest_analytic` | [Forest.lean · 24](lean/src/Forest.lean#L24) | [B3](proofs.md#b3) |
| `Lens.forest_total` | [Forest.lean · 49](lean/src/Forest.lean#L49) | [B3](proofs.md#b3) |
| `Lens.free_gate` | [OccupiedSlot.lean · 48](lean/src/OccupiedSlot.lean#L48) | [E2](proofs.md#proof-70) |
| `Lens.full_day` | [AddressTest.lean · 26](lean/src/AddressTest.lean#L26) | [J1](proofs.md#proof-152) |
| `Lens.full_dial` | [AllDialCosts.lean · 60](lean/src/AllDialCosts.lean#L60) | [§7](paper.md#main-167) · [F5](proofs.md#proof-97) |
| `Lens.gap_states` | [SixNeeded.lean · 75](lean/src/SixNeeded.lean#L75) | [§9](paper.md#main-192) · [L6](proofs.md#proof-228) |
| `Lens.gap_width` | [SixNeeded.lean · 48](lean/src/SixNeeded.lean#L48) | [§9](paper.md#main-192) · [L6](proofs.md#proof-228) |
| `Lens.grid` | [LensAligned.lean · 47](lean/src/LensAligned.lean#L47) | [D2](proofs.md#proof-53) |
| `Lens.grid_answer` | [GridAnswer.lean · 20](lean/src/GridAnswer.lean#L20) | [L1](proofs.md#proof-205) |
| `Lens.grid_inspection` | [FiniteGrid.lean · 44](lean/src/FiniteGrid.lean#L44) | [§9](paper.md#main-192) · [L1](proofs.md#proof-205) |
| `Lens.high_resolution` | [NecessaryLimit.lean · 47](lean/src/NecessaryLimit.lean#L47) | [K7](proofs.md#proof-192) |
| `Lens.hit_mark_at_limit` | [MinimalContacts.lean · 25](lean/src/MinimalContacts.lean#L25) | [H5](proofs.md#proof-129) |

### I to M

| Declaration | Lean source | Text |
| --- | --- | --- |
| `Lens.ideal_large` | [AvoidFrontiers.lean · 14](lean/src/AvoidFrontiers.lean#L14) | [K1](proofs.md#proof-164) |
| `Lens.identical_plans` | [ExchangeStart.lean · 55](lean/src/ExchangeStart.lean#L55) | [§5](paper.md#main-116) · [A3](proofs.md#a3) |
| `Lens.infinitely_many` | [ManyObservers.lean · 42](lean/src/ManyObservers.lean#L42) | [§5](paper.md#main-116) · [A4](proofs.md#proof-11) |
| `Lens.insensitive` | [DiaryLimits.lean · 21](lean/src/DiaryLimits.lean#L21) | [A1](proofs.md#proof-4) |
| `Lens.irredundant_hollow` | [SparePeople.lean · 46](lean/src/SparePeople.lean#L46) | [H5](proofs.md#proof-129) |
| `Lens.join_at` | [JoinedTails.lean · 35](lean/src/JoinedTails.lean#L35) | [A5](proofs.md#proof-15) |
| `Lens.joint_answers` | [OneDayTransfer.lean · 12](lean/src/OneDayTransfer.lean#L12) | [§6](paper.md#main-133) · [G2](proofs.md#proof-109) |
| `Lens.joint_section` | [TeamReturns.lean · 17](lean/src/TeamReturns.lean#L17) | [H5](proofs.md#proof-129) |
| `Lens.kept_borel` | [CompactNames.lean · 16](lean/src/CompactNames.lean#L16) | [B1](proofs.md#proof-20) · [F6](proofs.md#f6) |
| `Lens.lamp_tail` | [ExactClock.lean · 53](lean/src/ExactClock.lean#L53) | [D4](proofs.md#proof-61) |
| `Lens.landing_idem` | [IdempotentLanding.lean · 14](lean/src/IdempotentLanding.lean#L14) | [C2](proofs.md#proof-34) |
| `Lens.compact_list` | [FixedList.lean · 24](lean/src/FixedList.lean#L24) | [K10](proofs.md#proof-202) |
| `Lens.lift_meet` | [ProximityLift.lean · 44](lean/src/ProximityLift.lean#L44) | [C4](proofs.md#proof-40) |
| `Lens.lift_minimal` | [EssentialTwins.lean · 11](lean/src/EssentialTwins.lean#L11) | [C4](proofs.md#proof-40) |
| `Lens.lifts` | [AllReadings.lean · 17](lean/src/AllReadings.lean#L17) | [G2](proofs.md#proof-109) |
| `Lens.listed_boundary` | [AvoidListed.lean · 71](lean/src/AvoidListed.lean#L71) | [§7](paper.md#main-167) · [H4](proofs.md#proof-122) |
| `Lens.lose_every_bet` | [Forecasts.lean · 34](lean/src/Forecasts.lean#L34) | [§3](paper.md#main-72) · [B3](proofs.md#b3) |
| `Lens.loss_watch` | [OneMissing.lean · 35](lean/src/OneMissing.lean#L35) | [I4](proofs.md#proof-144) |
| `Lens.low_growth` | [NearLinear.lean · 21](lean/src/NearLinear.lean#L21) | [K9](proofs.md#proof-200) |
| `Lens.many_chances` | [ManyChances.lean · 18](lean/src/ManyChances.lean#L18) | [K8](proofs.md#proof-198) |
| `Lens.many_distal` | [DistalPart.lean · 24](lean/src/DistalPart.lean#L24) | [C3](proofs.md#proof-37) |
| `Lens.many_orders` | [WideBlocks.lean · 51](lean/src/WideBlocks.lean#L51) | [K6](proofs.md#proof-190) |
| `Lens.master_dial` | [RoomOnDial.lean · 49](lean/src/RoomOnDial.lean#L49) | [I5](proofs.md#i5) |
| `Lens.matched_enters` | [MatchingBranch.lean · 27](lean/src/MatchingBranch.lean#L27) | [I3](proofs.md#proof-141) |
| `Lens.matrix_rows` | [MatrixWords.lean · 32](lean/src/MatrixWords.lean#L32) | [L5](proofs.md#proof-225) |
| `Lens.matrix_strong` | [MatrixWords.lean · 20](lean/src/MatrixWords.lean#L20) | [L5](proofs.md#proof-225) |
| `Lens.matrix_uniform` | [MatrixWords.lean · 16](lean/src/MatrixWords.lean#L16) | [L5](proofs.md#proof-225) |
| `Lens.metric_display` | [MetricDisplay.lean · 42](lean/src/MetricDisplay.lean#L42) | [H1](proofs.md#proof-114) |
| `Lens.momentary` | [OneDayTable.lean · 16](lean/src/OneDayTable.lean#L16) | [§6](paper.md#main-133) · [G3](proofs.md#proof-111) |
| `Lens.moving_test` | [TravellingSet.lean · 56](lean/src/TravellingSet.lean#L56) | [§4](paper.md#main-94) |

### N to Q

| Declaration | Lean source | Text |
| --- | --- | --- |
| `Lens.near_open` | [MovingCore.lean · 21](lean/src/MovingCore.lean#L21) | [§4](paper.md#main-94) · [K3](proofs.md#proof-173) |
| `Lens.necessary_dial` | [UniversalDial.lean · 14](lean/src/UniversalDial.lean#L14) | [§4](paper.md#main-105) |
| `Lens.no_digit_copy` | [DifferentRecords.lean · 40](lean/src/DifferentRecords.lean#L40) | [§9](paper.md#main-192) · [L2](proofs.md#proof-209) |
| `Lens.no_margin` | [NoMargin.lean · 60](lean/src/NoMargin.lean#L60) | [§8](paper.md#main-176) · [J2](proofs.md#proof-155) |
| `Lens.no_other_plan` | [NoOtherPlan.lean · 55](lean/src/NoOtherPlan.lean#L55) | [K8](proofs.md#proof-198) |
| `Lens.obligatory` | [ProfileLaw.lean · 10](lean/src/ProfileLaw.lean#L10) | [§4](paper.md#main-87) · [F6](proofs.md#f6) |
| `Lens.observers_plans` | [ObserverSets.lean · 58](lean/src/ObserverSets.lean#L58) | [§5](paper.md#main-116) |
| `Lens.observes_closure` | [SelectedTests.lean · 38](lean/src/SelectedTests.lean#L38) | [A2](proofs.md#proof-7) |
| `Lens.occupied` | [KeepGoing.lean · 25](lean/src/KeepGoing.lean#L25) | [E2](proofs.md#proof-70) |
| `Lens.often_ideals` | [SyndeticDates.lean · 26](lean/src/SyndeticDates.lean#L26) | [K1](proofs.md#proof-164) |
| `Lens.on_board` | [TapeDiary.lean · 27](lean/src/TapeDiary.lean#L27) | [D3](proofs.md#proof-57) |
| `Lens.one_appointment` | [UniqueAppointment.lean · 44](lean/src/UniqueAppointment.lean#L44) | [I1](proofs.md#proof-135) |
| `Lens.one_bit_oscillates` | [LimitsOfVotes.lean · 53](lean/src/LimitsOfVotes.lean#L53) | [§8](paper.md#main-176) · [J2](proofs.md#proof-156) |
| `Lens.one_for_each` | [OneRadius.lean · 35](lean/src/OneRadius.lean#L35) | [K10](proofs.md#proof-202) |
| `Lens.one_in_closure` | [ApproachingMarks.lean · 44](lean/src/ApproachingMarks.lean#L44) | [§4](paper.md#main-87) |
| `Lens.one_less` | [InspectTheRow.lean · 20](lean/src/InspectTheRow.lean#L20) | [§2](paper.md#main-62) · [K8](proofs.md#proof-198) |
| `Lens.one_lifetime` | [OneLifetime.lean · 50](lean/src/OneLifetime.lean#L50) | [§7](paper.md#main-167) · [I1](proofs.md#proof-135) |
| `Lens.one_mark_test` | [AddressTest.lean · 96](lean/src/AddressTest.lean#L96) | [§8](paper.md#main-176) · [J1](proofs.md#proof-153) |
| `Lens.one_match` | [OneMatch.lean · 10](lean/src/OneMatch.lean#L10) | [§7](paper.md#main-167) · [I4](proofs.md#proof-144) |
| `Lens.one_per_colour` | [AllMinimal.lean · 67](lean/src/AllMinimal.lean#L67) | [§2](paper.md#main-40) |
| `Lens.one_per_team` | [OnePerTeam.lean · 32](lean/src/OnePerTeam.lean#L32) | [I4](proofs.md#proof-144) |
| `Lens.one_rule` | [OneSideEntry.lean · 11](lean/src/OneSideEntry.lean#L11) | [F4](proofs.md#proof-91) |
| `Lens.only_choices` | [SharpRow.lean · 31](lean/src/SharpRow.lean#L31) | [L5](proofs.md#proof-225) |
| `Lens.open_above` | [AvoidListed.lean · 15](lean/src/AvoidListed.lean#L15) | [H3](proofs.md#proof-120) |
| `Lens.open_closure` | [ClosureReadout.lean · 47](lean/src/ClosureReadout.lean#L47) | [§5](paper.md#main-116) |
| `Lens.open_coincidence` | [OpenVisits.lean · 34](lean/src/OpenVisits.lean#L34) | [K3](proofs.md#proof-173) |
| `Lens.open_inspections` | [InspectionEquivalence.lean · 18](lean/src/InspectionEquivalence.lean#L18) | [K4](proofs.md#proof-177) |
| `Lens.open_marks` | [AnalyticMarks.lean · 29](lean/src/AnalyticMarks.lean#L29) | [B1](proofs.md#proof-20) |
| `Lens.ordinary_automatic` | [BoundedReader.lean · 37](lean/src/BoundedReader.lean#L37) | [§9](paper.md#main-192) · [L1](proofs.md#proof-205) |
| `Lens.own_screen` | [TapeLight.lean · 50](lean/src/TapeLight.lean#L50) | [D3](proofs.md#proof-57) |
| `Lens.panel_regular` | [PanelInterior.lean · 70](lean/src/PanelInterior.lean#L70) | [§7](paper.md#main-167) · [F7](proofs.md#proof-103) |
| `Lens.panel_selected` | [OnePrivateMark.lean · 45](lean/src/OnePrivateMark.lean#L45) | [J1](proofs.md#proof-152) |
| `Lens.pare` | [Irredundant.lean · 37](lean/src/Irredundant.lean#L37) | [§2](paper.md#main-40) · [C1](proofs.md#c1) |
| `Lens.pare_entry` | [MinimalEntry.lean · 14](lean/src/MinimalEntry.lean#L14) | [F2](proofs.md#proof-86) |
| `Lens.parts_borel` | [PartialAnalytic.lean · 11](lean/src/PartialAnalytic.lean#L11) | [B1](proofs.md#proof-20) · [G3](proofs.md#proof-111) |
| `Lens.patch_onto` | [AllAnswers.lean · 10](lean/src/AllAnswers.lean#L10) | [G1](proofs.md#proof-106) |
| `Lens.phase_delay` | [ObservedPhase.lean · 56](lean/src/ObservedPhase.lean#L56) | [D4](proofs.md#proof-61) |
| `Lens.phase_translate` | [EveryReading.lean · 16](lean/src/EveryReading.lean#L16) | [I1](proofs.md#i1) |
| `Lens.plan_exact` | [AllMinimal.lean · 27](lean/src/AllMinimal.lean#L27) | [E1](proofs.md#proof-66) |
| `Lens.precise_palette` | [EveryRank.lean · 31](lean/src/EveryRank.lean#L31) | [E1](proofs.md#proof-66) |
| `Lens.private_row` | [ExceptionalPatch.lean · 33](lean/src/ExceptionalPatch.lean#L33) | [§6](paper.md#main-133) · [G1](proofs.md#proof-106) |
| `Lens.probe_runs` | [RawPositions.lean · 39](lean/src/RawPositions.lean#L39) | [§8](paper.md#main-176) · [J1](proofs.md#proof-152) |
| `Lens.proximal_shift` | [PairOnPanel.lean · 15](lean/src/PairOnPanel.lean#L15) | [E1](proofs.md#proof-67) |
| `Lens.prune` | [Irredundant.lean · 55](lean/src/Irredundant.lean#L55) | [C1](proofs.md#proof-31) |
| `Lens.prune_entry` | [NarrowApproach.lean · 37](lean/src/NarrowApproach.lean#L37) | [F2](proofs.md#proof-86) |

### R to S

| Declaration | Lean source | Text |
| --- | --- | --- |
| `Lens.rare_mismatch` | [Agreement.lean · 64](lean/src/Agreement.lean#L64) | [A3](proofs.md#proof-9) |
| `Lens.read_column` | [ReadTable.lean · 13](lean/src/ReadTable.lean#L13) | [L4](proofs.md#proof-220) |
| `Lens.read_returns` | [ReadTable.lean · 51](lean/src/ReadTable.lean#L51) | [L4](proofs.md#proof-220) |
| `Lens.read_strong` | [ReadTable.lean · 41](lean/src/ReadTable.lean#L41) | [L4](proofs.md#proof-220) |
| `Lens.recorded_digit` | [DelayedDigit.lean · 21](lean/src/DelayedDigit.lean#L21) | [D3](proofs.md#proof-57) |
| `Lens.recover_readings` | [RecoveredBank.lean · 51](lean/src/RecoveredBank.lean#L51) | [§8](paper.md#main-176) · [J2](proofs.md#proof-156) |
| `Lens.regular_separates` | [DistinctDials.lean · 23](lean/src/DistinctDials.lean#L23) | [§4](paper.md#main-105) · [F3](proofs.md#proof-89) |
| `Lens.regular_visits` | [PanelInterior.lean · 22](lean/src/PanelInterior.lean#L22) | [F7](proofs.md#proof-103) |
| `Lens.remove_sparse` | [DiaryLimits.lean · 9](lean/src/DiaryLimits.lean#L9) | [A1](proofs.md#proof-4) |
| `Lens.repeats_hue` | [CopyHue.lean · 30](lean/src/CopyHue.lean#L30) | [D2](proofs.md#proof-53) |
| `Lens.report_copy` | [FreeRoot.lean · 41](lean/src/FreeRoot.lean#L41) | [§3](paper.md#main-72) · [B3](proofs.md#b3) |
| `Lens.required_hit` | [TwoRequirements.lean · 44](lean/src/TwoRequirements.lean#L44) | [K3](proofs.md#proof-171) |
| `Lens.required_inside` | [ForcedColours.lean · 50](lean/src/ForcedColours.lean#L50) | [E3](proofs.md#proof-73) |
| `Lens.reserve_appointment` | [ReserveDigits.lean · 26](lean/src/ReserveDigits.lean#L26) | [I1](proofs.md#proof-135) |
| `Lens.resolution_answer` | [BoundaryCost.lean · 39](lean/src/BoundaryCost.lean#L39) | [§7](paper.md#main-167) · [H2](proofs.md#proof-117) |
| `Lens.resolution_price` | [BoundaryCost.lean · 33](lean/src/BoundaryCost.lean#L33) | [§7](paper.md#main-167) · [H2](proofs.md#proof-117) |
| `Lens.restarted` | [ClosureReadout.lean · 19](lean/src/ClosureReadout.lean#L19) | [§5](paper.md#main-116) |
| `Lens.restore_words` | [CheckReader.lean · 68](lean/src/CheckReader.lean#L68) | [L6](proofs.md#proof-233) |
| `Lens.returns_both` | [EveryPartReturns.lean · 39](lean/src/EveryPartReturns.lean#L39) | [§4](paper.md#main-94) · [K3](proofs.md#proof-171) |
| `Lens.returns_hyper` | [OneRightIdeal.lean · 11](lean/src/OneRightIdeal.lean#L11) | [K1](proofs.md#proof-164) |
| `Lens.rewire` | [FixedExperiment.lean · 35](lean/src/FixedExperiment.lean#L35) | [I5](proofs.md#i5) |
| `Lens.right_closed_iff` | [ClosedRight.lean · 35](lean/src/ClosedRight.lean#L35) | [K4](proofs.md#proof-177) |
| `Lens.right_inspections` | [InspectionEquivalence.lean · 13](lean/src/InspectionEquivalence.lean#L13) | [§2](paper.md#main-62) · [K4](proofs.md#proof-177) |
| `Lens.row_minimal` | [RowMachine.lean · 11](lean/src/RowMachine.lean#L11) | [K6](proofs.md#proof-190) |
| `Lens.same_at_cut` | [FirstDoor.lean · 41](lean/src/FirstDoor.lean#L41) | [F2](proofs.md#proof-86) |
| `Lens.same_branch` | [BankReadback.lean · 33](lean/src/BankReadback.lean#L33) | [E4](proofs.md#proof-77) |
| `Lens.same_clopen` | [SeparatingFamily.lean · 53](lean/src/SeparatingFamily.lean#L53) | [H1](proofs.md#proof-114) |
| `Lens.same_compact` | [NoSmallChange.lean · 63](lean/src/NoSmallChange.lean#L63) | [H5](proofs.md#proof-129) |
| `Lens.same_minimal` | [NoSmallChange.lean · 57](lean/src/NoSmallChange.lean#L57) | [§7](paper.md#main-167) · [H5](proofs.md#proof-129) |
| `Lens.same_questions` | [CompareStarts.lean · 25](lean/src/CompareStarts.lean#L25) | [§5](paper.md#main-116) · [A3](proofs.md#proof-9) |
| `Lens.same_splice` | [CommonTape.lean · 42](lean/src/CommonTape.lean#L42) | [A5](proofs.md#proof-15) |
| `Lens.same_summary` | [BadgeBits.lean · 44](lean/src/BadgeBits.lean#L44) | [K9](proofs.md#proof-200) |
| `Lens.sampling_needed` | [Survey.lean · 48](lean/src/Survey.lean#L48) | [§6](paper.md#main-133) · [G1](proofs.md#proof-107) |
| `Lens.scarce_iff` | [ScarceBoundary.lean · 56](lean/src/ScarceBoundary.lean#L56) | [§5](paper.md#main-116) · [A2](proofs.md#proof-7) |
| `Lens.search_step` | [ReaderSearch.lean · 42](lean/src/ReaderSearch.lean#L42) | [L4](proofs.md#proof-220) |
| `Lens.search_stops` | [SearchStop.lean · 14](lean/src/SearchStop.lean#L14) | [§9](paper.md#main-192) · [L4](proofs.md#proof-220) |
| `Lens.search_table` | [SearchStop.lean · 32](lean/src/SearchStop.lean#L32) | [§9](paper.md#main-192) · [L4](proofs.md#proof-220) |
| `Lens.search_words` | [SearchStop.lean · 41](lean/src/SearchStop.lean#L41) | [§9](paper.md#main-192) · [L4](proofs.md#proof-220) |
| `Lens.section_tail` | [AfterReset.lean · 40](lean/src/AfterReset.lean#L40) | [I1](proofs.md#i1) |
| `Lens.sections_far` | [PairOnPanel.lean · 33](lean/src/PairOnPanel.lean#L33) | [E1](proofs.md#proof-67) |
| `Lens.see_label` | [RowReturns.lean · 22](lean/src/RowReturns.lean#L22) | [K6](proofs.md#proof-190) |
| `Lens.see_row` | [RowReturns.lean · 34](lean/src/RowReturns.lean#L34) | [K6](proofs.md#proof-190) |
| `Lens.seed_central` | [DateBands.lean · 39](lean/src/DateBands.lean#L39) | [F1](proofs.md#f1) |
| `Lens.selected_iff` | [SelectedTests.lean · 62](lean/src/SelectedTests.lean#L62) | [A2](proofs.md#proof-7) |
| `Lens.selected_tag` | [MaskedWords.lean · 41](lean/src/MaskedWords.lean#L41) | [E2](proofs.md#proof-70) |
| `Lens.settled_group` | [GroupDigits.lean · 56](lean/src/GroupDigits.lean#L56) | [L4](proofs.md#proof-220) |
| `Lens.shape_clopen` | [ShapeTest.lean · 27](lean/src/ShapeTest.lean#L27) | [§4](paper.md#main-94) · [K3](proofs.md#proof-171) |
| `Lens.sharp_inspection` | [SharpInspections.lean · 32](lean/src/SharpInspections.lean#L32) | [K8](proofs.md#proof-198) |
| `Lens.side_subplan` | [OneSideEntry.lean · 34](lean/src/OneSideEntry.lean#L34) | [F4](proofs.md#proof-91) |
| `Lens.single_date` | [AtMostOnce.lean · 76](lean/src/AtMostOnce.lean#L76) | [§6](paper.md#main-133) |
| `Lens.single_display` | [SimultaneousCodes.lean · 43](lean/src/SimultaneousCodes.lean#L43) | [H1](proofs.md#proof-114) |
| `Lens.single_observer` | [OneObserver.lean · 55](lean/src/OneObserver.lean#L55) | [§5](paper.md#main-116) · [A5](proofs.md#proof-15) |
| `Lens.single_setting` | [FixedStart.lean · 25](lean/src/FixedStart.lean#L25) | [§4](paper.md#main-105) |
| `Lens.six_state_gap` | [TableGap.lean · 57](lean/src/TableGap.lean#L57) | [L5](proofs.md#proof-225) |
| `Lens.sixth_mark` | [SixNeeded.lean · 17](lean/src/SixNeeded.lean#L17) | [L6](proofs.md#proof-228) |
| `Lens.small_record` | [SmallRecord.lean · 41](lean/src/SmallRecord.lean#L41) | [§2](paper.md#main-62) · [K9](proofs.md#proof-200) |
| `Lens.snap_pins` | [Snap.lean · 62](lean/src/Snap.lean#L62) | [K6](proofs.md#proof-190) |
| `Lens.spare_loss` | [SparePeople.lean · 17](lean/src/SparePeople.lean#L17) | [§7](paper.md#main-167) · [H5](proofs.md#proof-129) |
| `Lens.splitting_bit` | [SplittingTape.lean · 41](lean/src/SplittingTape.lean#L41) | [C4](proofs.md#proof-40) |
| `Lens.strip_aligned` | [ExactClock.lean · 67](lean/src/ExactClock.lean#L67) | [D4](proofs.md#proof-61) |
| `Lens.survey_exact` | [Survey.lean · 21](lean/src/Survey.lean#L21) | [G1](proofs.md#proof-107) |
| `Lens.survey_instrument` | [OneDayTransfer.lean · 32](lean/src/OneDayTransfer.lean#L32) | [§6](paper.md#main-133) |
| `Lens.survey_null` | [ObservedPaths.lean · 23](lean/src/ObservedPaths.lean#L23) | [I5](proofs.md#proof-149) |
| `Lens.survey_price` | [SurveyPrice.lean · 32](lean/src/SurveyPrice.lean#L32) | [I5](proofs.md#proof-149) |

### T to Z

| Declaration | Lean source | Text |
| --- | --- | --- |
| `Lens.table_plans` | [TablePlans.lean · 41](lean/src/TablePlans.lean#L41) | [§9](paper.md#main-192) · [L4](proofs.md#proof-220) |
| `Lens.tape_minimal` | [TapeShift.lean · 42](lean/src/TapeShift.lean#L42) | [D3](proofs.md#proof-57) |
| `Lens.thick_difference` | [ScarceBoundary.lean · 44](lean/src/ScarceBoundary.lean#L44) | [A2](proofs.md#proof-7) |
| `Lens.thin_dial` | [OneSideEntry.lean · 48](lean/src/OneSideEntry.lean#L48) | [F4](proofs.md#proof-91) |
| `Lens.thin_entry` | [EntryRules.lean · 13](lean/src/EntryRules.lean#L13) | [H2](proofs.md#proof-117) |
| `Lens.thin_pair_trace` | [SparsePair.lean · 37](lean/src/SparsePair.lean#L37) | [H3](proofs.md#proof-120) |
| `Lens.thin_sections` | [ThinSections.lean · 38](lean/src/ThinSections.lean#L38) | [H3](proofs.md#proof-120) |
| `Lens.three_clopen_tests` | [ProximityAndChains.lean · 48](lean/src/ProximityAndChains.lean#L48) | [§4](paper.md#main-94) · [K3](proofs.md#proof-173) |
| `Lens.three_open_tests` | [ProximityAndChains.lean · 40](lean/src/ProximityAndChains.lean#L40) | [§4](paper.md#main-94) · [K3](proofs.md#proof-173) |
| `Lens.three_prices` | [PriceByLayer.lean · 39](lean/src/PriceByLayer.lean#L39) | [F4](proofs.md#proof-91) |
| `Lens.through_regularisation` | [ClosureReadout.lean · 37](lean/src/ClosureReadout.lean#L37) | [§5](paper.md#main-116) |
| `Lens.tile_bound` | [SingleTile.lean · 11](lean/src/SingleTile.lean#L11) | [L2](proofs.md#proof-209) |
| `Lens.tile_dates` | [TileEntry.lean · 54](lean/src/TileEntry.lean#L54) | [§9](paper.md#main-192) · [L2](proofs.md#proof-209) |
| `Lens.tile_extract` | [TileEntry.lean · 31](lean/src/TileEntry.lean#L31) | [L2](proofs.md#proof-209) |
| `Lens.tile_open` | [TileEntry.lean · 41](lean/src/TileEntry.lean#L41) | [§9](paper.md#main-192) · [L2](proofs.md#proof-209) |
| `Lens.transfer_all` | [DoubleTransfer.lean · 16](lean/src/DoubleTransfer.lean#L16) | [E3](proofs.md#proof-72) |
| `Lens.translate_closure` | [PositiveColour.lean · 26](lean/src/PositiveColour.lean#L26) | [F7](proofs.md#proof-103) |
| `Lens.translated_inside` | [PositiveColour.lean · 66](lean/src/PositiveColour.lean#L66) | [F7](proofs.md#proof-103) |
| `Lens.twice_cost` | [HalfGrid.lean · 12](lean/src/HalfGrid.lean#L12) | [§9](paper.md#main-192) |
| `Lens.two_boundary` | [ClopenContrast.lean · 60](lean/src/ClopenContrast.lean#L60) | [§4](paper.md#main-87) |
| `Lens.two_controls` | [SecondComplete.lean · 84](lean/src/SecondComplete.lean#L84) | [I3](proofs.md#five-rows) |
| `Lens.two_rows` | [MixedRows.lean · 51](lean/src/MixedRows.lean#L51) | [L6](proofs.md#proof-228) |
| `Lens.uniform_return` | [LocalTranslates.lean · 50](lean/src/LocalTranslates.lean#L50) | [F7](proofs.md#proof-103) |
| `Lens.universal_dial` | [UniversalDial.lean · 55](lean/src/UniversalDial.lean#L55) | [§4](paper.md#main-105) · [F5](proofs.md#proof-97) |
| `Lens.universal_images` | [UniversalImages.lean · 22](lean/src/UniversalImages.lean#L22) | [§2](paper.md#main-40) · [E4](proofs.md#proof-77) |
| `Lens.universal_minimal` | [OneExtra.lean · 55](lean/src/OneExtra.lean#L55) | [§2](paper.md#main-40) · [E4](proofs.md#proof-77) |
| `Lens.universal_regular` | [ProfileLaw.lean · 63](lean/src/ProfileLaw.lean#L63) | [§4](paper.md#main-87) |
| `Lens.unobserved` | [AvoidObservers.lean · 30](lean/src/AvoidObservers.lean#L30) | [I1](proofs.md#proof-135) |
| `Lens.view_translates` | [OneMissing.lean · 48](lean/src/OneMissing.lean#L48) | [I4](proofs.md#proof-144) |
| `Lens.visits_after` | [OpenVisits.lean · 13](lean/src/OpenVisits.lean#L13) | [K3](proofs.md#proof-173) |
| `Lens.watch_stable` | [TwinWatch.lean · 30](lean/src/TwinWatch.lean#L30) | [I1](proofs.md#proof-135) |
| `Lens.whole_family` | [AllSettingsSurvey.lean · 33](lean/src/AllSettingsSurvey.lean#L33) | [§7](paper.md#main-167) · [I5](proofs.md#proof-149) |
| `Lens.wide_clock` | [WindowLevels.lean · 26](lean/src/WindowLevels.lean#L26) | [F3](proofs.md#proof-89) |
| `Lens.widths_iff` | [GridAnswer.lean · 65](lean/src/GridAnswer.lean#L65) | [L1](proofs.md#l1) |
