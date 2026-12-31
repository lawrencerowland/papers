"""Clean build, axiom inventory, kernel replay, and statement-change controls.
Requires Python >=3.10 and Mathlib v4.8.0 in Lean's search path. No downloads.
"""
from __future__ import annotations
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent

# Dependencies first. No other proof folders or supplementary files are needed.
GROUPS = {
  "Upstream": [
    "Bricks",
    "Signals",
    "Tracks",
    "Digits",
    "Addresses",
    "Supply",
    "Calendar",
    "Timetables",
    "CompactTests",
    "Visits",
    "NoTimetable",
    "GraphCode",
    "Branches",
    "Diagonal",
    "Coding",
    "Complete"
  ],
  "Joint returns": [
    "DensityRuns",
    "Scattered",
    "Bundles",
    "JointTests",
    "Room",
    "Allocate",
    "Sightings",
    "PositiveCopies",
    "Retain",
    "Prescribed"
  ],
  "Original system": [
    "AllCarried",
    "ReturnFibre",
    "OpenTargets",
    "SinglePoint",
    "MarkedTarget",
    "ChangingSpace"
  ],
  "Strong centrality": [
    "LeftIdeals",
    "ManyThick",
    "WordAction",
    "RightIdeals",
    "SpacedIntervals",
    "ReturnPower",
    "EveryOpenTarget",
    "AlgebraicTarget"
  ],
  "Extension": [
    "Hue",
    "ReadingHue",
    "Selecting",
    "SmallTag",
    "AlbumCode",
    "Instructions",
    "LensPeriods",
    "LensRank",
    "LensWords",
    "LensSlots",
    "LensAligned",
    "LensView",
    "LensRepeats",
    "FilmTopology",
    "LensSystem",
    "LensLamp",
    "ThinChecks",
    "FromPaths",
    "LensFits",
    "LensMaximum",
    "LensPressure",
    "LensLabels",
    "KeepGoing",
    "ThroughLamp",
    "LampLogic",
    "EveryColumn",
    "EntireFibre",
    "InputDays",
    "AllPrograms",
    "LampTheorem",
    "AllOrNone",
    "BinaryLamp",
    "Sporadic",
    "RedOrBlue",
    "LensCouple",
    "CopyHue",
    "CompareHues",
    "ChoiceCarrier",
    "CarryingSize",
    "FiniteSpectrum",
    "CountingBasis",
    "CountingUpper",
    "HowMany",
    "SquareGraph",
    "MarkedBranch",
    "ReadAlbum",
    "OneSchedule",
    "AlbumBank",
    "SingleView",
    "AllViews",
    "OneBranch",
    "ListCarrier",
    "ListBorel",
    "PaletteRule",
    "MainRule",
    "TwoScores",
    "ScoringBorel",
    "ScoreGraph",
    "Forest",
    "Predictions",
    "Forecasts",
    "DelayedDigit",
    "BitStream",
    "TapeShift",
    "TapeLight",
    "TapeMoves",
    "TapeSchedule",
    "TapeDiary",
    "TapePalettes",
    "Mate",
    "NoChoice",
    "PredictionLamp",
    "ClosedMenu",
    "EveryColour",
    "OneForAll",
    "TapeClassification",
    "TapeFilters",
    "TapeSizes",
    "TapeThreshold",
    "TapeColumns",
    "ActivePositions",
    "TapeDays",
    "OneTape",
    "OneBit",
    "AnyColour",
    "Extremes",
    "HardOnTape",
    "Between",
    "HalfLight",
    "Representing",
    "ReadingLists",
    "ChangingMaps",
    "AllTargets",
    "TwoTracks",
    "LabelsRemain",
    "TrackLifts",
    "AllReadings",
    "OneReader",
    "SmallCovers",
    "Narrowing",
    "CantorOutputs",
    "OneMachine",
    "PositiveDays",
    "SameOpenDiary",
    "FineTags",
    "NullTests",
    "CostUnchanged",
    "CompleteRecord",
    "JointPrice",
    "ClosedReadings",
    "JointUpper",
    "PayForCopies",
    "CostBound",
    "CostAttained",
    "CompleteTable",
    "BankReadback",
    "FaithfulInputs",
    "DifferentStarts",
    "FreeRoot",
    "PowerFibre",
    "Irredundant",
    "ObservedPhase",
    "ReadingPhase",
    "PhaseInverse",
    "TapeOrigin",
    "CutReadings",
    "ChildDelays",
    "ExactClock",
    "CutCarriers",
    "DateBands",
    "InfiniteBands",
    "SharedBands",
    "ClockBands",
    "BroadLayers",
    "RegularFailure",
    "EveryRank",
    "RankCopies",
    "RankReader",
    "ApproachingMarks",
    "Switching",
    "SwitchBoundary",
    "RecurrentSide",
    "SideView",
    "SwitchCriterion",
    "MenuCosts",
    "OpenProfile",
    "ProfileColours",
    "ProfileMenu",
    "ProfileAnswers",
    "ProfilePrices",
    "AnalyticMarks",
    "AnalyticDates",
    "ProfileLaw",
    "ClopenContrast",
    "WindowLevels",
    "WindowCut",
    "FixedBoundary",
    "EnteringWindows",
    "DialReady",
    "ReadingLevels",
    "LimitView",
    "ColourDial",
    "MovingDial",
    "DialCatalogue",
    "DialMarks",
    "DialAnswers",
    "JointDiary",
    "UniversalDial",
    "FixedStart",
    "DistinctDials",
    "SectionPress",
    "OccupiedSlot",
    "MaskedWords",
    "WordTraces",
    "FromGrid",
    "SimultaneousView",
    "DoubleTransfer",
    "ForcedColours",
    "AudibleLimits",
    "AllMinimal",
    "OneExtra",
    "PlanImages",
    "UniversalImages",
    "PointwiseTimes",
    "Landing",
    "IdempotentLanding",
    "FiniteLanding",
    "PairCriterion",
    "MeetingWords",
    "PairOnPanel",
    "MetricProximity",
    "ExtraReport",
    "SmallExtension",
    "SplittingMarks",
    "EssentialTwins",
    "SplittingTape",
    "CountablePlan",
    "ProximityLift",
    "OneCollision",
    "CountableTwins",
    "DeleteOne",
    "BackwardStarts",
    "AtMostOnce",
    "ExceptionalPatch",
    "DiaryLimits",
    "Survey",
    "AllAnswers",
    "OneDayTransfer",
    "OneDayTable",
    "PartialDisplay",
    "PartialAnalytic",
    "PartialPrices",
    "ExactSurvey",
    "MinimalImages",
    "ScarceBoundary",
    "SelectedTests",
    "ClosureReadout",
    "ExchangeStart",
    "Agreement",
    "CompareStarts",
    "ObserverSets",
    "ManyObservers",
    "Stacks",
    "PrimaryBlocks",
    "CommonTape",
    "JoinedTails",
    "OneObserver",
    "PhaseScreen",
    "EveryReading",
    "MissedColour",
    "SmallImages",
    "DistalPart",
    "MatchingPrices",
    "FiniteFactor",
    "LandingTrace",
    "ApproachBelow",
    "BoundaryCost",
    "Submachine",
    "RecordedPairs",
    "SeparatingFamily",
    "RegisterClosure",
    "SimultaneousCodes",
    "MetricDisplay",
    "ExactEntries",
    "EntryRules",
    "DistalEntry",
    "CommonLayer",
    "LayerEntries",
    "PriceByLayer",
    "EntryBasis",
    "EntryAnalytic",
    "DialCosts",
    "ShortDials",
    "CompareMenus",
    "DialEntryAnswer",
    "AllDialCosts",
    "SinglePrices",
    "DialDisplays",
    "CompactApproach",
    "NarrowApproach",
    "MinimalEntry",
    "OneSideEntry",
    "BranchPlaces",
    "BranchLists",
    "AfterReset",
    "TwinWatch",
    "UniqueAppointment",
    "ReserveDigits",
    "SecondReading",
    "SecondEvidence",
    "WrongBranch",
    "MatchingBranch",
    "SecondLaw",
    "BranchAnswer",
    "BranchPrices",
    "SecondProgramme",
    "CompactNames",
    "CompactAnalytic",
    "SecondComplete",
    "SecondStart",
    "ObservationTest",
    "RawPositions",
    "OnePrivateMark",
    "AddressTest",
    "SparseRead",
    "ErrorsByTime",
    "EventualRecovery",
    "NoMargin",
    "RecoveredBank",
    "LimitsOfVotes",
    "Needles",
    "RowSteps",
    "Snap",
    "Mend",
    "StampBits",
    "Badges",
    "DressedRow",
    "RowMenu",
    "RowWord",
    "WideBlocks",
    "RowCylinder",
    "RowReturns",
    "RowMachine",
    "RowPairs",
    "NecessaryLimit",
    "DemandedBadges",
    "IsolatedBadge",
    "ForcedDistal",
    "FiniteInspections",
    "BlankReturn",
    "MissesEveryDay",
    "LimitedOrders",
    "LowPins",
    "DisjointFailures",
    "ManyChances",
    "SharpInspections",
    "NoOtherPlan",
    "PositiveLimits",
    "EachIdeal",
    "StarAtZero",
    "EveryRightTest",
    "ClosureInAnySize",
    "ReadBadges",
    "AllFiniteShifts",
    "FixEachStart",
    "AlgebraicReturns",
    "OneRightIdeal",
    "SyndeticDates",
    "EveryView",
    "UpperReturns",
    "TwoRequirements",
    "SharedTolerance",
    "AlmostPeriodicSets",
    "Rectangles",
    "RightAndTogether",
    "AvoidFrontiers",
    "OpenVisits",
    "EnteredTogether",
    "OpenStrong",
    "OpenRight",
    "IntrinsicChain",
    "ProximityAndChains",
    "TravellingSet",
    "MovingCore",
    "EveryPartReturns",
    "ShapeTest",
    "InsideSemigroup",
    "CrossingSemigroup",
    "ClosedInspection",
    "OpenInspections",
    "RightTranslations",
    "FromInside",
    "ClosedRight",
    "InspectionEquivalence",
    "InspectTheRow",
    "InspectionCore",
    "PareInspections",
    "InspectionsAndPrice",
    "FiniteTail",
    "TailRecurrence",
    "SpineMarks",
    "OneRadius",
    "FixedList",
    "BadgeBits",
    "TwoChunks",
    "PinComplexity",
    "NearLinear",
    "RightExtension",
    "SmallRecord",
    "AlignedLimits",
    "FiniteGrid",
    "GridAnswer",
    "ColumnValues",
    "ColumnProduct",
    "ColumnRows",
    "TableTests",
    "ReaderBlocks",
    "BoundedReader",
    "GroupDigits",
    "ReaderColumns",
    "ReadTable",
    "RowWords",
    "TablePlans",
    "ReaderSearch",
    "SearchStop",
    "DoubleMarks",
    "HalfGrid",
    "FreeDigits",
    "FullColumns",
    "DisplayMatrix",
    "MatrixTable",
    "MatrixWords",
    "SharpRow",
    "HalfSharp",
    "TableGap",
    "LongTiles",
    "SingleTile",
    "OtherCopy",
    "Anywhere",
    "FinitelyManyImages",
    "TileEntry",
    "DifferentRecords",
    "RetainedCopies",
    "OrbitCopies",
    "ClosedArrivals",
    "ReturnPairs",
    "SparsePair",
    "ThinSections",
    "AvoidListed",
    "MinimalContacts",
    "TeamReturns",
    "ShapeSpace",
    "ShapeRecurrence",
    "ShapeOrbit",
    "MovingMarks",
    "CountableHoles",
    "NoSmallChange",
    "SparePeople",
    "ClockObstruction",
    "FirstDoor",
    "AvoidObservers",
    "OneLifetime",
    "OneMissing",
    "OnePerTeam",
    "OneMatch",
    "RoomOnDial",
    "FixedExperiment",
    "ObservedPaths",
    "SurveyPrice",
    "AllSettingsSurvey",
    "NeutralIdeal",
    "CalmTransfer",
    "CalmAnchor",
    "LocalTranslates",
    "PositiveColour",
    "PanelInterior",
    "MixedRows",
    "SixNeeded",
    "CheckReader",
    "Binary5",
    "Binary6"
  ]
}

CHANGES = {
 "two_rows": [
  "a ≠ j",
  "a = j"
 ],
 "gap_width": [
  "5 ≤ d",
  "6 ≤ d"
 ],
 "gap_states": [
  "6 ≤ Fintype.card Q",
  "7 ≤ Fintype.card Q"
 ],
 "binary_five": [
  "¬Uniform Bits5.tape",
  "Uniform Bits5.tape"
 ],
 "binary_six": [
  "days Bits6.tape ∉ central",
  "days Bits6.tape ∈ central"
 ],
 "calm_ideal": [
  "∀ n, calmTimes n ∈ q",
  "∀ n, calmTimes n ∉ q"
 ],
 "calm_label": [
  "present {x} v d",
  "¬ present {x} v d"
 ],
 "calm_anchor": [
  "minimalPlan A B s z ⊆ K",
  "K ⊆ minimalPlan A B s z"
 ],
 "uniform_return": [
  "∀ i < n,",
  "∀ i ≤ n,"
 ],
 "translate_closure": [
  "(litTape A s z h) ∈ alongDays",
  "(litTape A s z h) ∉ alongDays"
 ],
 "translated_inside": [
  "(litTape A s z h) ∈ U",
  "(litTape A s z h) ∉ U"
 ],
 "regular_visits": [
  "(minimalPlan A B s z) U",
  "(minimalPlan A B s z) Uᶜ"
 ],
 "panel_inside": [
  "K ⊆ closure U",
  "K ⊆ U"
 ],
 "panel_regular": [
  "irredundant nextBit x K",
  "¬ irredundant nextBit x K"
 ],
 "edge_witness": [
  "∩ edgeTimes",
  "∪ edgeTimes"
 ],
 "over_start": [
  "(a,y) ∈",
  "(a,y) ∉"
 ],
 "thin_pair_trace": [
  "Dense (pairTrace",
  "¬ Dense (pairTrace"
 ],
 "thin_sections": [
  "(a,b) ∉ R",
  "(a,b) ∈ R"
 ],
 "listed_boundary": [
  "∈ central ↔",
  "∉ central ↔"
 ],
 "hit_mark_at_limit": [
  "(p+q) z =",
  "(p+q) z ≠"
 ],
 "joint_section": [
  "K ⊆ overAt",
  "K = overAt"
 ],
 "entry_shape": [
  "jointEntry T x",
  "¬ jointEntry T x"
 ],
 "copy_sections": [
  "Dense Kᶜ",
  "Dense K"
 ],
 "hollow_entry": [
  "Dense Kᶜ",
  "Dense K"
 ],
 "same_minimal": [
  "↔ leastEntry",
  "↔ ¬ leastEntry"
 ],
 "same_compact": [
  "↔ compactEntry",
  "↔ ¬ compactEntry"
 ],
 "spare_loss": [
  "¬ approaches",
  "approaches"
 ],
 "irredundant_hollow": [
  "Dense Kᶜ",
  "Dense K"
 ],
 "entry_phase": [
  "⊆ commonPhase",
  "= commonPhase"
 ],
 "sparse_edge": [
  "↔ compactEntry",
  "↔ ¬ compactEntry"
 ],
 "first_door": [
  "∈ central",
  "∉ central"
 ],
 "same_at_cut": [
  "↔ leastEntry",
  "↔ ¬ leastEntry"
 ],
 "one_appointment": [
  "transverse nextBit",
  "¬ transverse nextBit"
 ],
 "reserve_appointment": [
  "∈ appointment",
  "∉ appointment"
 ],
 "unobserved": [
  "x ∉ watchList",
  "x ∈ watchList"
 ],
 "one_lifetime": [
  "∧ oneLifetime",
  "∧ ¬ oneLifetime"
 ],
 "watch_null": [
  " = 0",
  " ≠ 0"
 ],
 "one_per_team": [
  "∃! y",
  "¬ ∃! y"
 ],
 "no_repeat_loss": [
  "i = j",
  "i ≠ j"
 ],
 "loses_always": [
  "¬ MapsTo",
  "MapsTo"
 ],
 "master_dial": [
  "↔ x ∈ D",
  "↔ x ∉ D"
 ],
 "fixed_experiment": [
  "∃ x,",
  "∀ x,"
 ],
 "rewire": [
  "↔ p ∈ D",
  "↔ p ∉ D"
 ],
 "master_evidence": [
  "∉ watchList b) ∧",
  "∈ watchList b) ∧"
 ],
 "blind_path": [
  " = R s",
  " ≠ R s"
 ],
 "survey_price": [
  " = 1 ∧",
  " = 0 ∧"
 ],
 "all_settings_survey": [
  "↔ p ∈ D",
  "↔ p ∉ D"
 ],
 "whole_family": [
  " = 1 ∧",
  " = 0 ∧"
 ],
 "uniform_tiles": [
  "(Fintype.card Q)",
  "0"
 ],
 "aligned_sample": [
  "m*t y+r+i",
  "m*t y+r+i+1"
 ],
 "tile_bound": [
  "F.card ≤ d",
  "F.card < d"
 ],
 "finite_irredundant": [
  "K.Finite",
  "K.Infinite"
 ],
 "second_survives": [
  "InjOn",
  "¬InjOn"
 ],
 "anywhere_bound": [
  "2*F.card ≤ d",
  "2*F.card < d"
 ],
 "finite_right_entry": [
  "⊆ closure U",
  "⊆ U"
 ],
 "tile_price": [
  "2*F.card",
  "3*F.card"
 ],
 "tile_extract": [
  "J ⊆ K",
  "J ⊆ U"
 ],
 "tile_dates": [
  "U ∈ central",
  "U ∉ central"
 ],
 "different_observations": [
  "PS ((",
  "¬PS (("
 ],
 "no_digit_copy": [
  "PS ((",
  "¬PS (("
 ],
 "partial_step": [
  "D.scan 1 i ∘ partialColumn D t",
  "partialColumn D t ∘ D.scan 1 i"
 ],
 "search_step": [
  "= nextSearch",
  "≠ nextSearch"
 ],
 "search_stops": [
  "= explored D n",
  "≠ explored D n"
 ],
 "search_table": [
  "zeroDigit D ∘ f",
  "f ∘ zeroDigit D"
 ],
 "search_words": [
  "o (f x) = o (f y)",
  "o (f x) ≠ o (f y)"
 ],
 "disjoint_second": [
  "Disjoint K",
  "¬Disjoint K"
 ],
 "twice_cost": [
  "2*s.card",
  "3*s.card"
 ],
 "half_states": [
  "2*s.card ≤ Fintype.card Q",
  "2*s.card < Fintype.card Q"
 ],
 "realise_maps": [
  "A 0 = id",
  "A 0 ≠ id"
 ],
 "can_restore": [
  "Uniform (readerWord",
  "¬Uniform (readerWord"
 ],
 "matrix_product": [
  "a + (b - P j r)",
  "a + (b - P k r)"
 ],
 "forced_line": [
  "i = r",
  "i ≠ r"
 ],
 "matrix_strong": [
  "∀ j, ∃ i",
  "∃ i, ∀ j"
 ],
 "matrix_right": [
  "∃ i, ∀ j",
  "∀ j, ∃ i"
 ],
 "matrix_rows": [
  "∃ i, ∀ j",
  "∀ j, ∃ i"
 ],
 "other_injective": [
  "Injective",
  "¬Injective"
 ],
 "only_choices": [
  "range (otherLine D) ⊆ H",
  "H ⊆ range (otherLine D)"
 ],
 "half_exact": [
  "(Fintype.card G)",
  "(Fintype.card G+1)"
 ],
 "every_half": [
  "(normalReader l A)) n",
  "(normalReader l A)) (n+1)"
 ],
 "row_yes": [
  "∃ i, ∀ j, M i j = true",
  "∀ j, ∃ i, M i j = true"
 ],
 "high_unit": [
  "highDigits b p",
  "¬highDigits b p"
 ],
 "column_mul": [
  "columnAt a p ∘ columnAt a q",
  "columnAt a q ∘ columnAt a p"
 ],
 "column_lift": [
  "columnAt a p = f",
  "columnAt a p ≠ f"
 ],
 "lift_left_cell": [
  "q+q=q",
  "q+q≠q"
 ],
 "lift_right_cell": [
  "columnAt a q = f",
  "columnAt a q ≠ f"
 ],
 "table_left_iff": [
  "leftTable a V",
  "rightTable a V"
 ],
 "table_right_iff": [
  "rightTable a V",
  "leftTable a V"
 ],
 "aligned_read": [
  "D.scan n i (pass D x t)",
  "D.scan n t (pass D x i)"
 ],
 "reader_width": [
  "(Fintype.card Q)",
  "(Fintype.card Q - 1)"
 ],
 "reader_plan": [
  "o x = false",
  "o x = true"
 ],
 "automatic_answer": [
  "Inside.RightSide.hyper",
  "Inside.Strong"
 ],
 "settled_group": [
  "settled (grouped D l)",
  "¬settled (grouped D l)"
 ],
 "compressed_action": [
  "i+m.val",
  "i+1+m.val"
 ],
 "compressed_table": [
  "separatedAt D.base",
  "¬separatedAt D.base"
 ],
 "read_column": [
  "= readerWord D (columnAt (compressed D) p x)",
  "= readerWord D x"
 ],
 "read_strong": [
  "leftTable",
  "rightTable"
 ],
 "read_returns": [
  "rightTable",
  "leftTable"
 ],
 "covers_row": [
  "rowWords D x o g ⊆ G",
  "G ⊆ rowWords D x o g"
 ],
 "table_plans": [
  "smallestRow D x o G",
  "¬smallestRow D x o G"
 ],
 "small_sample": [
  "s.card ≤ d",
  "s.card > d"
 ],
 "grid_finite": [
  "(allPowers w).Finite",
  "(allPowers w).Infinite"
 ],
 "fixed_price": [
  "D.card < d",
  "d ≤ D.card"
 ],
 "grid_inspection": [
  "∧ irredundant",
  "∧ ¬irredundant"
 ],
 "grid_plan": [
  "w 0 = false",
  "w 0 = true"
 ],
 "grid_answer": [
  "days w ∈ central",
  "days w ∉ central"
 ],
 "widths_iff": [
  "(allPowers w).Finite",
  "(allPowers w).Infinite"
 ],
 "dye_effect": [
  "dyeBit d g = dyeBit d h",
  "dyeBit d g ≠ dyeBit d h"
 ],
 "few_sizes": [
  "i.unpair.1 < r",
  "r ≤ i.unpair.1"
 ],
 "same_summary": [
  " = seenBadge (sequenceOf v",
  " ≠ seenBadge (sequenceOf v"
 ],
 "same_window": [
  "= pinWord (u+i)",
  "≠ pinWord (u+i)"
 ],
 "count_windows": [
  "k+4+2*r",
  "k+2*r"
 ],
 "low_growth": [
  "≤ n^(d+1)",
  "≤ n^d"
 ],
 "period_found": [
  "w (t+j) = w j",
  "w (t+j) ≠ w j"
 ],
 "strong_hits": [
  "w (t*i) = true",
  "w (t*i) = false"
 ],
 "at_least_linear": [
  "n < numberSeen w n",
  "n ≥ numberSeen w n"
 ],
 "small_record": [
  "∧ days w ∉ central",
  "∧ days w ∈ central"
 ],
 "last_or_same": [
  "i ≤ k",
  "i > k"
 ],
 "fixes_changes": [
  "= spine g",
  "= spine 0"
 ],
 "apart_spine": [
  "¬ meetAt",
  "meetAt"
 ],
 "one_for_each": [
  "rowStep^[t] z ∈ U",
  "rowStep^[t] z ∉ U"
 ],
 "one_travels": [
  "travelsNear T x K",
  "¬travelsNear T x K"
 ],
 "fails_radii": [
  "¬ individualRadii",
  "individualRadii"
 ],
 "compact_list": [
  "¬ recursAbove",
  "recursAbove"
 ],
 "take_internal": [
  "r+q=p",
  "q+r=p"
 ],
 "has_rectangle": [
  "p+p=p → p ∈ S",
  "p+p=p → p ∉ S"
 ],
 "closed_iff_inspections": [
  "↔ finitePartyPlan",
  "↔ ¬finitePartyPlan"
 ],
 "send_test": [
  "p ∈ sendsInside",
  "p ∉ sendsInside"
 ],
 "left_after": [
  "(· + q) '' L",
  "(q + ·) '' L"
 ],
 "closed_open_test": [
  "IsClosed K ∧ inspectsFromInside",
  "IsClosed K ∧ ¬inspectsFromInside"
 ],
 "closed_unit": [
  "q+p=p",
  "p+q=p"
 ],
 "absorbs_limit": [
  "p+q ∈ unitsIn",
  "q+p ∈ unitsIn"
 ],
 "right_closed_iff": [
  "↔ throughClosed",
  "↔ ¬throughClosed"
 ],
 "right_inspections": [
  "∧ inspections",
  "∧ ¬inspections"
 ],
 "open_inspections": [
  "∃ K ⊆ closure U",
  "∃ K ⊆ U"
 ],
 "return_to_actual": [
  "(rightMarks T x R))",
  "(rightMarks T x R)ᶜ)"
 ],
 "finite_strength": [
  "∉ central",
  "∈ central"
 ],
 "one_less": [
  "¬Chorus.found",
  "Chorus.found"
 ],
 "dense_witness": [
  "closure Y = K",
  "closure Y ≠ K"
 ],
 "finite_tight": [
  "↔ irredundant",
  "↔ ¬irredundant"
 ],
 "finite_inside_iff": [
  "∧ approaches",
  "∧ ¬approaches"
 ],
 "follows": [
  "travelsNear T x K",
  "¬travelsNear T x K"
 ],
 "moving_test": [
  "∧ travelsNear",
  "∧ ¬travelsNear"
 ],
 "near_open": [
  "travelsNear T x (coreOf P)",
  "travelsNear T x (P 0)"
 ],
 "near_clopen_test": [
  "IsClosed K ∧ recursAbove",
  "IsClosed K ∧ ¬recursAbove"
 ],
 "returns_both": [
  "hausdorffDist (T^[n] '' K) K < ε",
  "hausdorffDist (T^[n] '' K) K ≥ ε"
 ],
 "any_shape": [
  "∧ fullShape",
  "∧ ¬fullShape"
 ],
 "no_smaller_shape": [
  "→ J = K",
  "→ J ≠ K"
 ],
 "often_ideals": [
  "positiveDates A ∈ p",
  "positiveDates A ∉ p"
 ],
 "carries_escorts": [
  "escorts T x K",
  "¬ escorts T x K"
 ],
 "strong_escorts": [
  "↔ escorts",
  "↔ ¬ escorts"
 ],
 "above_ideals": [
  "fitsAbove T p K K",
  "¬ fitsAbove T p K K"
 ],
 "two_requirements": [
  "∧ recursAbove",
  "∧ ¬ recursAbove"
 ],
 "required_hit": [
  "→ ((T^[n] '' K) ∩ W).Nonempty",
  "→ ¬ ((T^[n] '' K) ∩ W).Nonempty"
 ],
 "assigned_test": [
  "↔ escorts",
  "↔ ¬ escorts"
 ],
 "common_fixer": [
  "agrees T p K",
  "¬agrees T p K"
 ],
 "ideal_cross": [
  "q+q=q",
  "q+q≠q"
 ],
 "right_together": [
  "∧ escorts",
  "∧ ¬ escorts"
 ],
 "closed_diary": [
  "↔ positiveDates (Diary T x U) ∈",
  "↔ positiveDates (Diary T x U) ∉"
 ],
 "visits_after": [
  "∈ p+q",
  "∈ q+p"
 ],
 "open_coincidence": [
  "∈ p ↔",
  "∉ p ↔"
 ],
 "inside_closure": [
  "K ⊆ closure U",
  "K ⊆ U"
 ],
 "strong_open": [
  "escorts T x (closure U)",
  "escorts T x U"
 ],
 "right_open": [
  "∃ K ⊆ closure U",
  "∃ K ⊆ U"
 ],
 "nested_core": [
  "Chorus.carries T x (coreOf P)",
  "¬Chorus.carries T x (coreOf P)"
 ],
 "open_chain_test": [
  "escorts T x (coreOf P)",
  "¬ escorts T x (coreOf P)"
 ],
 "three_open_tests": [
  "individualRadii S z (closure V)",
  "individualRadii S z V"
 ],
 "three_clopen_tests": [
  "recursAbove S K",
  "¬recursAbove S K"
 ],
 "colour_required": [
  "= dot i",
  "≠ dot i"
 ],
 "misses_globally": [
  "¬ MapsTo",
  "MapsTo"
 ],
 "fails_diary": [
  "∉ central",
  "∈ central"
 ],
 "travel_add": [
  "travel T p ∘ travel T q",
  "travel T q ∘ travel T p"
 ],
 "inspected_strong": [
  "Inside.Strong",
  "¬Inside.Strong"
 ],
 "same_right": [
  "q+p=p",
  "p+q=p"
 ],
 "fixed_star": [
  "∈ starSet",
  "∉ starSet"
 ],
 "fixed_success": [
  "∈ smallerLamp",
  "∉ smallerLamp"
 ],
 "one_right": [
  "Inside.RightSide.hyper",
  "¬Inside.RightSide.hyper"
 ],
 "recurrent_diary": [
  "days w ∉ central",
  "days w ∈ central"
 ],
 "shifted_matches": [
  "∈ pure b+r",
  "∉ pure b+r"
 ],
 "algebraic_equiv": [
  "↔ A ∈ central",
  "↔ A ∉ central"
 ],
 "recurrent_right": [
  "¬Inside.RightSide.via_f",
  "Inside.RightSide.via_f"
 ],
 "closure_equiv": [
  "↔ A ∈ central",
  "↔ A ∉ central"
 ],
 "least_order": [
  "2^i ∣ t",
  "¬2^i ∣ t"
 ],
 "keep_low": [
  "∉ lightCut",
  "∈ lightCut"
 ],
 "range_of_misses": [
  "∃ m ≥ n",
  "∀ m ≥ n"
 ],
 "many_chances": [
  "∃ D",
  "∀ D"
 ],
 "all_sizes": [
  "F.card ≤ k",
  "F.card ≤ k+1"
 ],
 "one_per_date": [
  "failsParties T J Z k",
  "¬ failsParties T J Z k"
 ],
 "sharp_inspection": [
  "failsParties T J W k",
  "¬failsParties T J W k"
 ],
 "pins_converge": [
  "𝓝 limitLabel",
  "𝓝 seedLabel"
 ],
 "strike_pin": [
  "strike i (pin i)",
  "strike i limitLabel"
 ],
 "snap_pins": [
  "take n (tailBits i.val)",
  "take n (dot i.val)"
 ],
 "amend_all": [
  "∃ z ∈ panelRow",
  "∀ z ∈ panelRow"
 ],
 "seq_merge": [
  "pin i",
  "limitLabel"
 ],
 "chunk_word": [
  "∀ i < 2^n",
  "∀ i ≤ 2^n"
 ],
 "finite_glance": [
  "u ∈ U",
  "u ∉ U"
 ],
 "see_row": [
  "∈ U)",
  "∉ U)"
 ],
 "row_minimal": [
  "Minimal",
  "¬Minimal"
 ],
 "row_carries": [
  "bare seedLabel",
  "bare limitLabel"
 ],
 "row_distal": [
  "¬ meetAt",
  "meetAt"
 ],
 "every_pin": [
  "∈ K",
  "∉ K"
 ],
 "forced_distal": [
  "K.Infinite",
  "K.Finite"
 ],
 "badgeCode_all": [
  "d ≤ i",
  "d > i"
 ],
 "badge_family": [
  "Injective manyBadges",
  "Surjective manyBadges"
 ],
 "tiles_positive": [
  "printed (tiles n t)",
  "¬printed (tiles n t)"
 ],
 "high_resolution": [
  "m < reach d",
  "m ≥ reach d"
 ],
 "every_badge": [
  "∈ K",
  "∉ K"
 ],
 "forced_single": [
  "{solitary}",
  "∅"
 ],
 "forced_crowd": [
  "range copies",
  "∅"
 ],
 "forget_badges": [
  " = rowStep",
  " ≠ rowStep"
 ],
 "inspection_test": [
  "∃ q ∈ envelope",
  "∀ q ∈ envelope"
 ],
 "finite_still": [
  "K ∩ lightCutᶜ",
  "K ∩ lightCut"
 ],
 "one_pin_misses": [
  "∃ i",
  "∀ i"
 ],
 "isolated_deletion": [
  "¬ MapsTo",
  "MapsTo"
 ],
 "all_comparisons": [
  "¬ PS",
  "PS"
 ],
 "raw_questions": [
  "¬ PS",
  "PS"
 ],
 "separating_opens": [
  "∀ i, ¬ PS",
  "∃ i, ¬ PS"
 ],
 "probe_runs": [
  "5*p 1",
  "5*p 0"
 ],
 "exact_mark": [
  "B = allGraph",
  "B ≠ allGraph"
 ],
 "panel_selected": [
  "A = B",
  "A ≠ B"
 ],
 "one_mark_test": [
  "↔ route",
  "↔ ¬route"
 ],
 "recode": [
  "D n",
  "D (n+1)"
 ],
 "accurate": [
  "= answerAt",
  "≠ answerAt"
 ],
 "arbitrarily_sparse": [
  "StrictMono s",
  "StrictAnti s"
 ],
 "no_margin": [
  "¬ Chorus.carries",
  "Chorus.carries"
 ],
 "recover_readings": [
  "Measurable D",
  "Continuous D"
 ],
 "one_bit_oscillates": [
  "Dense G",
  "IsClosed G"
 ],
 "enters_jointly": [
  "∈ central",
  "∉ central"
 ],
 "trim_entry": [
  "(K ∩ alignedStarts) U",
  "(K ∪ alignedStarts) U"
 ],
 "pare_entry": [
  "∃ J ⊆ K",
  "∀ J ⊆ K"
 ],
 "thin_dial": [
  "∃ J ⊆ K",
  "∀ J ⊆ K"
 ],
 "one_rule": [
  "∨ K ⊆ screened M",
  "∧ K ⊆ screened M"
 ],
 "section_tail": [
  "g i - z i",
  "g i - z i + 1"
 ],
 "second_diary": [
  "= Diary nextBit",
  "≠ Diary nextBit"
 ],
 "second_boundary": [
  "= frontier",
  "≠ frontier"
 ],
 "second_static": [
  "∩ V) (secondTarget key₀ r y g ∩ V)",
  "∩ V) (secondTarget key₀ r y g)"
 ],
 "forced_branch": [
  "y = keyed v₀",
  "y ≠ keyed v₀"
 ],
 "matched_enters": [
  "compactEntry",
  "¬compactEntry"
 ],
 "branch_answer": [
  "(q,z,l) ∈ C",
  "(q,z,l) ∉ C"
 ],
 "compact_analytic": [
  "AnalyticSet",
  "IsClosed"
 ],
 "second_required": [
  "secondLaw a R B C",
  "secondLaw a R B ∅"
 ],
 "two_controls": [
  "allSecond V",
  "¬allSecond V"
 ],
 "one_record": [
  "w ∈ D",
  "w ∉ D"
 ],
 "second_complete": [
  "∈ central",
  "∉ central"
 ],
 "above_visits": [
  "carries T x",
  "¬carries T x"
 ],
 "entry_first": [
  "finiteTest S y₀ (closure D) 0",
  "finiteTest S y₀ D 0"
 ],
 "resolution_price": [
  "entryCost S (f x) D n",
  "finiteTest S (f x) D n"
 ],
 "resolution_answer": [
  "∈ central",
  "∉ central"
 ],
 "entry_open_closure": [
  "finiteTest S y (closure D) n",
  "finiteTest S y D n"
 ],
 "metric_display": [
  ".Countable",
  ".Finite"
 ],
 "single_display": [
  "IsClosed Z",
  "IsOpen Z"
 ],
 "actual_resolution": [
  "∃ K ⊆ U",
  "∀ K ⊆ U"
 ],
 "thin_entry": [
  "∃ J ⊆ K",
  "∀ J ⊆ K"
 ],
 "entry_order": [
  "approaches T K V",
  "¬approaches T K V"
 ],
 "three_prices": [
  "(screened E) n ∨",
  "(screened E) n ∧"
 ],
 "entry_analytic": [
  "AnalyticSet",
  "IsClosed"
 ],
 "dial_entry_answer": [
  "∈ B n",
  "∈ B (n+1)"
 ],
 "full_dial": [
  "allPricesAtDial O",
  "¬allPricesAtDial O"
 ],
 "single_prices": [
  "(n+1) ↔",
  "n ↔"
 ],
 "entry_complete": [
  "∈ central",
  "∉ central"
 ],
 "count_dial": [
  ".Countable",
  ".Finite"
 ],
 "identical_plans": [
  "Chorus.carries T x {y}",
  "¬Chorus.carries T x {y}"
 ],
 "rare_mismatch": [
  "¬ PS",
  "PS"
 ],
 "same_questions": [
  "Chorus.carries T x K",
  "¬Chorus.carries T x K"
 ],
 "observers_plans": [
  "∃ x ∈ J",
  "∀ x ∈ J"
 ],
 "infinitely_many": [
  "J.Infinite",
  "J.Finite"
 ],
 "single_observer": [
  "Infinite Joined",
  "Finite Joined"
 ],
 "join_at": [
  "∃ t : ℕ",
  "∀ t : ℕ"
 ],
 "phase_unique": [
  "Bijective",
  "¬Bijective"
 ],
 "never_inside": [
  "¬ MapsTo",
  "MapsTo"
 ],
 "exactly_one_missing": [
  "∃! y",
  "∀ y"
 ],
 "many_distal": [
  "J.Infinite",
  "J.Finite"
 ],
 "finite_costs": [
  "(f x) L n",
  "(f x) L (n+1)"
 ],
 "finite_models": [
  "BijOn f K L",
  "¬ BijOn f K L"
 ],
 "all_minimal": [
  "K = minimalPlan",
  "K ≠ minimalPlan"
 ],
 "universal_images": [
  "Injective u",
  "Surjective u"
 ],
 "exact_branch": [
  "insert z (spanOf H)",
  "spanOf H"
 ],
 "universal_minimal": [
  "irredundant nextBit",
  "¬irredundant nextBit"
 ],
 "finite_pair_test": [
  "∧ separateOn T K",
  "∨ separateOn T K"
 ],
 "delete_either": [
  " ∨ ",
  " ∧ "
 ],
 "delete_test": [
  "¬Chorus.carries",
  "Chorus.carries"
 ],
 "compact_pair_test": [
  "∧ separateOn nextBit K",
  "∨ separateOn nextBit K"
 ],
 "countable_twins": [
  "K.Infinite",
  "K.Finite"
 ],
 "exact_day": [
  " : U = V",
  " : U ≠ V"
 ],
 "private_row": [
  "μ i (exceptions b) = 0",
  "μ i (exceptions b) ≠ 0"
 ],
 "invariant_null": [
  "= 0",
  "= 1"
 ],
 "single_date": [
  ".Subsingleton",
  ".Infinite"
 ],
 "sampling_needed": [
  "inspected b f P = univ",
  "inspected b f P ≠ univ"
 ],
 "answer_lower": [
  "Injective v",
  "Surjective v"
 ],
 "accidental_dense": [
  "t > n",
  "t < n"
 ],
 "joint_answers": [
  " = tapeCalendar",
  " ≠ tapeCalendar"
 ],
 "exact_survey": [
  "↔ jointLaw",
  "↔ ¬jointLaw"
 ],
 "scarce_iff": [
  "¬ PS",
  "PS"
 ],
 "selected_iff": [
  "closure U ⊆ closure V",
  "closure V ⊆ closure U"
 ],
 "restarted": [
  "closure U ⊆ closure V",
  "closure U = closure V"
 ],
 "open_closure": [
  "Chorus.found T x (closure U)",
  "Chorus.found T x U"
 ],
 "bank_injective": [
  "Injective",
  "Surjective"
 ],
 "distinctive_family": [
  "Injective f",
  "Surjective f"
 ],
 "report_copy": [
  "M i (r t) = univ",
  "M i (r t) = ∅"
 ],
 "pare": [
  "J ⊆ K",
  "J ⊂ K"
 ],
 "exact_clock": [
  "clockSize k",
  "clockSize k+1"
 ],
 "lamp_tail": [
  ": z ∈ alignedStarts",
  ": z ∈ torch"
 ],
 "one_date": [
  "alignedStarts",
  "torch"
 ],
 "trim_cut": [
  "K ∩ alignedStarts",
  "K ∩ torch"
 ],
 "cut_agreement": [
  "K ⊆ V",
  "K ⊆ Vᶜ"
 ],
 "shared_bands": [
  "I.Infinite",
  "I.Finite"
 ],
 "regular_failure": [
  "frontier (F i) = litCut",
  "frontier (F i) = ∅"
 ],
 "precise_palette": [
  "litTape A s z",
  "litTape B s z"
 ],
 "one_in_closure": [
  "(closure U) 0",
  "(closure U) 1"
 ],
 "closure_required": [
  "(closure U)",
  "U"
 ],
 "universal_regular": [
  "IsOpen U",
  "IsClopen U"
 ],
 "clopen_profile": [
  "coherent a ∧ collapsed a",
  "coherent a ∨ collapsed a"
 ],
 "two_boundary": [
  "(closure V) 1",
  "(closure V) 0"
 ],
 "window_initial": [
  "D ∩ E",
  "D ∪ E"
 ],
 "window_limit": [
  "D ∪ E",
  "D ∩ E"
 ],
 "fixed_boundary": [
  "∩ alignedStarts",
  "∩ torch"
 ],
 "dial_criterion": [
  "(screened E) ∨",
  "(screened E) ∧"
 ],
 "dial_identity": [
  "y = z",
  "y ≠ z"
 ],
 "universal_dial": [
  "sameEvidence O ∧",
  "sameEvidence O ∨"
 ],
 "single_setting": [
  "∃ x ∈ board",
  "∀ x ∈ board"
 ],
 "regular_separates": [
  "Often (differ",
  "¬Often (differ"
 ],
 "complete_records": [
  "Injective f",
  "Surjective f"
 ],
 "take_pad": [
  "= z",
  "≠ z"
 ],
 "lower": [
  "take l x = take l y",
  "take l x ≠ take l y"
 ],
 "named": [
  "ask i = V",
  "ask i = Vᶜ"
 ],
 "reserved": [
  "challenge vault = ∅",
  "challenge vault = univ"
 ],
 "usual": [
  "challenge i = ask i",
  "challenge i ⊂ ask i"
 ],
 "dot_inj": [
  "Injective dot",
  "Surjective dot"
 ],
 "resolution": [
  "resolved n V",
  "resolved 0 V ∧ n = 0"
 ],
 "later": [
  "column k = b",
  "column k = b+1"
 ],
 "code_exists": [
  "certified A s i",
  "certified A s (i+1)"
 ],
 "read_back": [
  "∃ i, certified",
  "∀ i, certified"
 ],
 "initial_part": [
  "u.1 = v.1",
  "u.1 ≠ v.1"
 ],
 "same_pick": [
  "↔ pick v",
  "↔ ¬pick v"
 ],
 "returns_table": [
  "= table n h",
  "≠ table n h"
 ],
 "same_render": [
  "= render v",
  "≠ render v"
 ],
 "request_dark": [
  "request (dark A) j = 0",
  "request (dark A) j = dot 0"
 ],
 "use_chart": [
  "k ∈ challenge i",
  "k ∉ challenge i"
 ],
 "period": [
  "last k+1",
  "last k+2"
 ],
 "grows": [
  "k < p k",
  "k+1 < p k"
 ],
 "divides": [
  "p k ∣ p l",
  "p l ∣ p k"
 ],
 "room": [
  "+ p k ≤ p (k+1)",
  "+ p k < p (k+1)"
 ],
 "keep_rank": [
  "= rank i",
  "= rank i+1"
 ],
 "rank_inside": [
  "= rank i",
  "= rank i+1"
 ],
 "turn_twice": [
  "turn (a+b)",
  "turn a"
 ],
 "starting": [
  "= block k u i",
  "≠ block k u i"
 ],
 "at_zero": [
  "u.1,0,u.2.2.2",
  "u.1,0,0"
 ],
 "neutral": [
  "p k*1+i",
  "p k*2+i"
 ],
 "audit": [
  "p k*2+i) = turn",
  "p k*3+i) = turn"
 ],
 "signal": [
  "p k*3+i",
  "p k*1+i"
 ],
 "same_lamp": [
  "↔ clear (reel (dark B)",
  "↔ ¬clear (reel (dark B)"
 ],
 "grid": [
  "aligned (reel u) a k v f g",
  "aligned (reel u) (a+1) k v f g"
 ],
 "within": [
  ".2.2+g",
  ".2.2"
 ],
 "read_turn": [
  "take n x.2.2 + take n g",
  "take n x.2.2"
 ],
 "repeats": [
  "0 < t ∧ p k",
  "0 = t ∧ p k"
 ],
 "precision": [
  "patch n x ⊆ V",
  "patch n x ⊆ Vᶜ"
 ],
 "minimal": [
  "Minimal step",
  "¬Minimal step"
 ],
 "lamp_clopen": [
  "IsClopen lamp",
  "¬IsClopen lamp"
 ],
 "outside": [
  "start A ∉ lamp",
  "start A ∈ lamp"
 ],
 "fixed": [
  "= Diary step (start B)",
  "≠ Diary step (start B)"
 ],
 "all_observed": [
  "t ∈ Diary step a (filterBy V)",
  "t ∈ Diary step a (filterBy ∅)"
 ],
 "zero_safe": [
  "0 ∉ holes u",
  "0 ∈ holes u"
 ],
 "sparse": [
  "¬PS",
  "PS"
 ],
 "path_works": [
  "yes A (ask i)",
  "¬yes A (ask i)"
 ],
 "fit_limit": [
  "fits R W (moves d C)",
  "¬fits R W (moves d C)"
 ],
 "first_fit": [
  "∃ C, fits",
  "∀ C, fits"
 ],
 "most": [
  "∃ C, largest",
  "∀ C, largest"
 ],
 "mandatory": [
  "-d ∈ C",
  "-d ∉ C"
 ],
 "root": [
  "u.1 = true",
  "u.1 = false"
 ],
 "forced": [
  "- d ∈ R 0",
  "- d ∈ R 1"
 ],
 "question_shift": [
  "z - sample j",
  "z - sample (j+1)"
 ],
 "agree_bank": [
  "B = A",
  "B ≠ A"
 ],
 "occupied": [
  "p k*1+i ∈ W",
  "p k*1+i ∉ W"
 ],
 "keep_choosing": [
  "∃ i, certified B",
  "∀ i, certified B"
 ],
 "any_witness": [
  "ask i ⊆ V",
  "ask i ⊆ Vᶜ"
 ],
 "through": [
  "V = univ ∨",
  "V = ∅ ∨"
 ],
 "test_analytic": [
  "∈ central",
  "∉ central"
 ],
 "one_column": [
  "↔ x ∈ S",
  "↔ x ∉ S"
 ],
 "entire_fibre": [
  "obeys E ∧ columns E",
  "obeys E ∨ columns E"
 ],
 "on_day": [
  "reel (dark A) t",
  "reel (dark A) (t+1)"
 ],
 "same_outside": [
  "= display (step^[t] b)",
  "≠ display (step^[t] b)"
 ],
 "one_machine": [
  "ruleFor T L c D H W",
  "ruleFor T ∅ c D H W"
 ],
 "all_or_none": [
  "↔ b",
  "↔ ¬b"
 ],
 "binary_system": [
  "words V =",
  "words V ≠"
 ],
 "comparison": [
  "x ∈ DC",
  "x ∉ DC"
 ],
 "companion": [
  "y 0 = true",
  "y 0 = false"
 ],
 "sp_between": [
  "¬PS D",
  "PS D"
 ],
 "twin": [
  "turn 0 (x-z)",
  "turn 0 x"
 ],
 "copy_hue": [
  "4 ≤ j",
  "5 ≤ j"
 ],
 "exact_rank": [
  "rank t = k",
  "rank t = k+1"
 ],
 "home_colour": [
  "Continuous (friend A",
  "¬Continuous (friend A"
 ],
 "precision_all": [
  "x ∈ V",
  "x ∉ V"
 ],
 "carry_palette": [
  "'' U)",
  "'' ∅)"
 ],
 "colour_image": [
  "'' V) = V",
  "'' V) = Vᶜ"
 ],
 "every_hue": [
  "Surjective (fun",
  "Injective (fun"
 ],
 "prescribed_sizes": [
  "lamp n ↔ x ∈ F n",
  "lamp n ↔ x ∈ F (n+1)"
 ],
 "finite_basis": [
  "↔ covering",
  "↔ ¬covering"
 ],
 "tupleBorel": [
  "MeasurableSet (tupleOK",
  "¬MeasurableSet (tupleOK"
 ],
 "exact_sizes": [
  "↔ controlled",
  "↔ ¬controlled"
 ],
 "two_not_borel": [
  "∧ ¬MeasurableSet",
  "∧ MeasurableSet"
 ],
 "depict": [
  "IsClosed C ∧",
  "IsOpen C ∧"
 ],
 "branch_of": [
  "(o,y) ∈ C",
  "(o,y) ∉ C"
 ],
 "correct_row": [
  "take n (H r)",
  "take n (H (r+1))"
 ],
 "vault_signal": [
  "= z - render s k",
  "≠ z - render s k"
 ],
 "schedule": [
  "supported A (observations",
  "¬supported A (observations"
 ],
 "can_show": [
  "LeftInverse display f",
  "¬LeftInverse display f"
 ],
 "full_spectrum": [
  "holds A univ",
  "holds A ∅"
 ],
 "recorded": [
  "display '' K",
  "display '' (∅ : Set State)"
 ],
 "all_digits": [
  "x ∈ D",
  "x ∉ D"
 ],
 "recover_data": [
  "∧ spanOf H ⊆ D",
  "∧ spanOf H ⊆ Dᶜ"
 ],
 "permitted": [
  "D = univ ∨",
  "D = ∅ ∨"
 ],
 "list_near": [
  "((n:ℝ)+1)",
  "((n:ℝ)+2)"
 ],
 "analytic_lists": [
  "p.1) (spanOf p.2)",
  "p.1) (spanOf p.2)ᶜ"
 ],
 "all_palettes": [
  "↔ lawful S",
  "↔ ¬lawful S"
 ],
 "always_scored": [
  "∃ u v, scored",
  "∀ u v, scored"
 ],
 "covers_every": [
  "∃ b, canScore",
  "∀ b, canScore"
 ],
 "no_colour": [
  "answerColour true",
  "answerColour false"
 ],
 "forest_analytic": [
  "AnalyticSet forest",
  "AnalyticSet forestᶜ"
 ],
 "forest_total": [
  "∃ z, (x,z)",
  "∀ z, (x,z)"
 ],
 "pin_down": [
  "↔ z = paintWord",
  "↔ z ≠ paintWord"
 ],
 "always_wrong": [
  "≠ foil g x n",
  "= foil g x n"
 ],
 "lose_every_bet": [
  "(1/2:ℝ)^n",
  "(1/3:ℝ)^n"
 ],
 "ink_shift": [
  "= ink (advance^[t] x) i",
  "= ink (advance^[t] x) (i+1)"
 ],
 "beam": [
  "(5*t) ↔",
  "(5*t+1) ↔"
 ],
 "no_stray": [
  "5 ∣ t",
  "10 ∣ t"
 ],
 "tape_minimal": [
  "Minimal nextBit",
  "¬Minimal nextBit"
 ],
 "torch_clopen": [
  "IsClopen torch",
  "¬IsClopen torch"
 ],
 "read_colour": [
  "= (α t).2.2 k",
  "= (α t).2.2 (k+1)"
 ],
 "read_tape": [
  "screen '' K",
  "screen '' (∅ : Set Tape)"
 ],
 "common_section": [
  "range g ⊆ torch",
  "range g ⊆ torchᶜ"
 ],
 "tape_section": [
  "spanOf H ⊆ V",
  "spanOf H ⊇ V"
 ],
 "permitted_tape": [
  "D = univ ∨",
  "D = ∅ ∨"
 ],
 "alone": [
  "∃ z ∈ D, (q,z) ∈ R",
  "∃ z ∈ D, (q,z) ∉ R"
 ],
 "no_first_digit": [
  "g x 0 = 1",
  "g x 1 = 1"
 ],
 "red_blue_selection": [
  "z = dot 0 ∨ z = dot 1",
  "z = dot 0 ∧ z = dot 1"
 ],
 "forces": [
  "compulsory (f x) (paintWord (h x))",
  "¬compulsory (f x) (paintWord (h x))"
 ],
 "every_prediction": [
  "≠ b n",
  "= b n"
 ],
 "zero_probability": [
  "(1/2:ℝ)^n",
  "(1/2:ℝ)^(n+1)"
 ],
 "entire_report": [
  "D = univ",
  "D = ∅"
 ],
 "all_even_given": [
  "M i x = univ",
  "M i x = ∅"
 ],
 "predict_and_cover": [
  "(1/2:ℝ)^n",
  "(1/3:ℝ)^n"
 ],
 "no_small_menu": [
  "screen '' K = univ",
  "screen '' K = ∅"
 ],
 "tape_iff": [
  "↔ lawful S",
  "↔ ¬lawful S"
 ],
 "tape_correct": [
  "↔ x ∈ E V",
  "↔ x ∈ E Vᶜ"
 ],
 "tape_sizes": [
  "torch n ↔ x ∈ F n",
  "torch n ↔ x ∉ F n"
 ],
 "two_tape_not_borel": [
  "torch 1) ∧",
  "torch 0) ∧"
 ],
 "tape_columns": [
  "columns E",
  "¬columns E"
 ],
 "active_screen": [
  "address A k ≠ address B k",
  "address A k = address B k"
 ],
 "one_edge": [
  "observed t A = observed t B",
  "observed t A ≠ observed t B"
 ],
 "tape_outside": [
  "x.val t = y.val t",
  "x.val t ≠ y.val t"
 ],
 "universal_tape": [
  "@together τ H",
  "¬@together τ H"
 ],
 "one_bit": [
  "x = y",
  "x ≠ y"
 ],
 "two_bits": [
  "x.val 0 = true",
  "x.val 0 = false"
 ],
 "spot": [
  "5*p n + 3",
  "5*p n + 2"
 ],
 "different": [
  "x ≠ y",
  "x = y"
 ],
 "any_colour": [
  "↔ AnalyticSet R",
  "↔ AnalyticSet Rᶜ"
 ],
 "extremes": [
  "screen '' K = univ",
  "screen '' K = ∅"
 ],
 "closed_strip": [
  "IsClosed strip",
  "IsOpen strip"
 ],
 "sandwich": [
  "hard B",
  "¬ hard B"
 ],
 "both_complete": [
  "∧ AnalyticComplete",
  "∨ AnalyticComplete"
 ],
 "complete_without_screen": [
  "oneOf univ",
  "oneOf ∅"
 ],
 "half_bit": [
  "x.val 8 = false",
  "x.val 8 = true"
 ],
 "represented": [
  "∧ realisesLists u",
  "∧ ¬realisesLists u"
 ],
 "permitted_lists": [
  "closure (range y) ⊆ D",
  "closure (range y) ⊆ Dᶜ"
 ],
 "permitted_tuples": [
  "range y ⊆ range x",
  "range y = range x"
 ],
 "all_recorded": [
  "AnalyticSet (recordSets T v)",
  "AnalyticSet (recordSets T v)ᶜ"
 ],
 "same_targets": [
  "↔ Chorus.found (T q)",
  "↔ ¬Chorus.found (T q)"
 ],
 "same_bounds": [
  "(v q) D n",
  "(v q) D (n+1)"
 ],
 "same_returns": [
  "(v q) D ∈ central",
  "(v q) D ∉ central"
 ],
 "track_left": [
  "tracks x y) = x",
  "tracks x y) = y"
 ],
 "hidden_closed": [
  "IsClosed hiddenColours",
  "IsOpen hiddenColours"
 ],
 "graph_inj": [
  "Injective graphOf",
  "Surjective graphOf"
 ],
 "labelled_lists": [
  "∧ labelledLists j",
  "∧ ¬labelledLists j"
 ],
 "distinguish": [
  "Injective u",
  "Surjective u"
 ],
 "keep_label": [
  "closure (range y) ⊆ decoded",
  "closure (range y) = decoded"
 ],
 "all_targets": [
  "(v q) D",
  "(v q) Dᶜ"
 ],
 "all_bounds": [
  "(v q) D n",
  "(v q) D (n+1)"
 ],
 "all_calendars": [
  "(v q) D ∈ central",
  "(v q) D ∉ central"
 ],
 "one_reader": [
  "Continuous u ∧ Injective u",
  "Continuous u ∧ Surjective u"
 ],
 "prescribed_balls": [
  "whichBall X n u = f n",
  "whichBall X n u ≠ f n"
 ],
 "close_step": [
  "≤ unitRadius n + unitRadius n",
  "≤ unitRadius n"
 ],
 "maps_onto": [
  "∧ Surjective c",
  "∧ Bijective c"
 ],
 "any_space": [
  "modelsAll X c",
  "¬modelsAll X c"
 ],
 "reset_ink": [
  "= ink (reel stock) t",
  "= ink (reel stock) (t+1)"
 ],
 "settles": [
  "= ink (reel stock) t",
  "= ink (reel stock) (t+1)"
 ],
 "active_forever": [
  "≠ tracks x y",
  "= tracks x y"
 ],
 "never_seen": [
  "∉ hiddenColours",
  "∈ hiddenColours"
 ],
 "core_dense": [
  "closure coreLight = torch",
  "closure coreLight = univ"
 ],
 "enlarge_diary": [
  "= tapeCalendar",
  "≠ tapeCalendar"
 ],
 "row_inj": [
  "Injective (addRow",
  "Surjective (addRow"
 ],
 "labelled_row": [
  "rowID y = b",
  "rowID y ≠ b"
 ],
 "outside_seal": [
  "= Diary nextBit x torch",
  "≠ Diary nextBit x torch"
 ],
 "outside_board": [
  "x ∉ exceptionalStarts b",
  "x ∈ exceptionalStarts b"
 ],
 "null_tests": [
  "μ i (exceptionalStarts b) = 0",
  "μ i (exceptionalStarts b) = 1"
 ],
 "ordinary_dense": [
  "Dense (exceptionalStarts b)ᶜ",
  "Dense (exceptionalStarts b)"
 ],
 "retained_open": [
  "IsOpen (retained b c D)",
  "IsClosed (retained b c D)"
 ],
 "retained_closure": [
  "= torch",
  "= univ"
 ],
 "retain_sets": [
  "(v q) D",
  "(v q) Dᶜ"
 ],
 "retain_bounds": [
  "(v q) D n",
  "(v q) D (n+1)"
 ],
 "every_question": [
  "allQuestions b X c",
  "¬allQuestions b X c"
 ],
 "universal_record": [
  "indistinguishable",
  "¬indistinguishable"
 ],
 "complete_record": [
  "∧ @indistinguishable τ",
  "∧ ¬@indistinguishable τ"
 ],
 "cycles": [
  "= range x",
  "≠ range x"
 ],
 "finite_rule": [
  "range x ⊆ spread y",
  "range x = spread y"
 ],
 "belongs": [
  "∀ n, nearList",
  "∃ n, nearList"
 ],
 "tuples_analytic": [
  "AnalyticSet {p",
  "¬AnalyticSet {p"
 ],
 "unrestricted_analytic": [
  "AnalyticSet {p",
  "¬AnalyticSet {p"
 ],
 "bound_joint": [
  "jointLaw S F",
  "¬jointLaw S F"
 ],
 "priced_analytic": [
  "AnalyticSet (priced S F)",
  "AnalyticSet (priced S F)ᶜ"
 ],
 "count_marks": [
  "n ≤ m",
  "n < m"
 ],
 "endless_marks": [
  "¬range (numbered y)",
  "range (numbered y)"
 ],
 "full_price": [
  "(q,y) ∈ S",
  "(q,y) ∉ S"
 ],
 "short_price": [
  "(q,y) ∈ F m",
  "(q,y) ∈ F (m+1)"
 ],
 "pay_full": [
  "readValue f) (spread y)",
  "readValue f) ∅"
 ],
 "pay_finite": [
  "readValue f) (spread y)) n",
  "readValue f) (spread y)) 0"
 ],
 "all_prices": [
  "asksTogether nextBit u O S F",
  "¬asksTogether nextBit u O S F"
 ],
 "complete_table": [
  "Injective u ∧",
  "Surjective u ∧"
 ],
 "ordinary_table": [
  "↔ jointLaw S F",
  "↔ ¬jointLaw S F"
 ],
 "loose_agreement": [
  "= Diary nextBit x torch",
  "≠ Diary nextBit x torch"
 ],
 "loose_topology": [
  "= torch ∧",
  "= univ ∧"
 ],
 "joint_readout": [
  "Surjective f ∧",
  "Bijective f ∧"
 ]
}


def need(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def run(d, *args, fail=False):
    env = os.environ.copy()
    extra = os.pathsep.join(str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p)
    env['LEAN_PATH'] = os.pathsep.join(p for p in (str(d), extra) if p)
    p = subprocess.run(args, cwd=d, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    need((p.returncode == 1 if fail else p.returncode == 0), (args,p.returncode,p.stdout))
    return p.stdout


def build(d, source):
    text = source.read_text(encoding='utf-8')
    wanted = re.findall(r'^#print axioms\s+(\S+)',text,re.M)
    declared = re.findall(r'^theorem\s+(\S+)',text,re.M)
    need(len(wanted)==len(set(wanted))==len(declared)>0 and
         all(a==b or a.endswith('.'+b) for a,b in zip(wanted,declared)),source)
    need(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b',re.sub(r'/-.*?-/','',text,flags=re.S)),source)
    shutil.copyfile(source,d/source.name)
    out = run(d,'lean','-o',source.stem+'.olean',source.name)
    need('warning:' not in out and 'error:' not in out, out)
    found = []
    for line in out.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
        need(m is not None, (source,line))
        deps = set(m.group(2).split(', ')) if m.group(2) else set()
        need(deps <= {'propext','Classical.choice','Quot.sound'},line)
        found.append(m.group(1))
    need(wanted==found,(source,wanted,found))
    print(f"  {source.stem:<19} {len(found):3} declarations audited",flush=True)
    return len(found)


def control(d, name):
    lines = (ROOT/name).read_text(encoding='utf-8').splitlines()
    (d/name).write_text('\n'.join(lines)+'\n',encoding='utf-8')
    need(not run(d,'lean',name).strip(), name)
    regions = []
    for idx,line in enumerate(lines):
        if '-- TEST ' not in line:
            continue
        label = line.split('-- TEST ')[1]
        old,new = CHANGES[label]
        need(line.count(old)==1,line)
        lines[idx]=line.replace(old,new)
        nextblank=lines.index('',idx+1)
        regions.append((idx+1,nextblank,label))
    wrong='Altered'+name
    (d/wrong).write_text('\n'.join(lines)+'\n',encoding='utf-8')
    out=run(d,'lean',wrong,fail=True)
    errors = [int(n) for n in re.findall(r'^'+re.escape(wrong)+
                    r':(\d+):\d+: error: (?:application )?type mismatch', out,re.M)]
    need(len(errors)==len(regions)==len(CHANGES)==out.count('error:') and
         all(lo <= n <= hi for (lo,hi,_),n in zip(regions,errors)),out)
    print(f"{name}: {len(errors)} correct statements accepted, {len(errors)} altered versions rejected",
          flush=True)
    return {label for _,_,label in regions}


def check_reading(d):
    """Replay the two expanded types and the test of the same-start reading."""
    source = ROOT/'Claim.lean'
    need(build(d, source) == 3, source)
    print(run(d, 'lean', '--run', str(ROOT/'Replay.lean'), 'Claim').strip(), flush=True)
    text = source.read_text(encoding='utf-8')
    old = 'passes T x U ↔ ∃ V : ℕ → Set X,'
    new = ('(∃ W : Set X, IsOpen W ∧ x ∈ W ∧ '
           '∀ n : ℕ, 0 < n → T^[n] x ∈ W → T^[n] x ∈ U) ↔ ∃ V : ℕ → Set X,')
    need(text.count(old) == 1, old)
    wrong = 'WrongStart.lean'
    (d/wrong).write_text(text.replace(old, new), encoding='utf-8')
    out = run(d, 'lean', wrong, fail=True)
    ln = next(i for i, v in enumerate(text.splitlines(), 1) if 'Lens.near_open' in v)
    need(re.search(r'^WrongStart\.lean:' + str(ln) +
                   r':\d+: error: (?:application )?type mismatch', out, re.M), out)
    print('Claim.lean: the proof rejected a witness fixed at the original start.',
          flush=True)


def audit(d):
    version = run(d, 'lean', '--version').strip()
    print(version, flush=True)
    need('version 4.8.0,' in version, 'Use Lean 4.8.0 with Mathlib v4.8.0')
    modules = [s for group in GROUPS.values() for s in group]
    need(len(modules) == len(set(modules)) == 481 and
         {p.stem for p in (ROOT/'src').glob('*.lean')} == set(modules),
         'Unexpected source inventory')
    for label, group in GROUPS.items():
        count = sum(build(d, ROOT/'src'/(s+'.lean')) for s in group)
        print(label, 'named theorems audited:', count, flush=True)
        print(run(d, 'lean', '--run', str(ROOT/'Replay.lean'), *group).strip(), flush=True)
    labels = control(d, 'Claims.lean')
    need(labels == set(CHANGES) and len(labels) == 520, labels)
    print('All extension checks passed.', flush=True)
    check_reading(d)
    print('All checks passed.', flush=True)


def main():
    with tempfile.TemporaryDirectory(prefix='one-point-') as path:
        audit(Path(path).resolve())


if __name__ == '__main__':
    main()
