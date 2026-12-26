theory Audit_Banach
  imports Explicit_Choice
begin

section \<open>Machine checks for theory ancestry, definitions and proof dependencies\<close>

ML_val \<open>
let
  val base = @{theory ZF}
  val here = @{theory}
  val _ = if Config.get_global here Goal.quick_and_dirty
          then error "Dirty proof mode" else ()
  fun names thy = map Context.theory_long_name (Theory.ancestors_of thy)
  val delta = subtract (op =) (names base) (names here)
  val expected = map (fn n => "Basis_Choice." ^ n) [
       "Abstract_Banach",
       "Balanced_Kernel",
       "Banach_Choice",
       "Banach_Premise",
       "Block_Points",
       "Block_Readings",
       "Bounded_Space",
       "Consensus",
       "Coordinate_Parts",
       "Descending_Repair",
       "Enumeration",
       "Equal_Slots",
       "Equivalence",
       "Explicit_Choice",
       "Few_Slots",
       "Field_Sums",
       "Finite_Centres",
       "Finite_Codes",
       "Finite_Coordinates",
       "Finite_Levels",
       "Finite_Ranks",
       "Finite_Spanning",
       "Finite_Tally",
       "Function_Choice",
       "Hamel_Coordinates",
       "Hamming_Step",
       "Least_Radius",
       "Limit_Arithmetic",
       "Linear_Combinations",
       "Linear_Space",
       "Magnitude",
       "Mask_Words",
       "Minimum_Words",
       "Next_Point",
       "Order_Arithmetic",
       "Ordered_Span",
       "Ordered_Tests",
       "Ordinal_Select",
       "Point_Operations",
       "Point_Space",
       "Probe_Completion",
       "Probe_Norm",
       "Rational_Digits",
       "Repair_Slots",
       "Row_Files",
       "Row_Rank",
       "Row_Transfer",
       "Scalar_Convergence",
       "Scalar_Limits",
       "Scalar_Order",
       "Scalar_Suprema",
       "Signed_Levels",
       "Slot_Decode",
       "Slot_Spaces",
       "Small_Views",
       "Space_Reduction",
       "Stage_Buckets",
       "Sum_Probes",
       "Tagged_Arrays",
       "Test_Matrices",
       "Uniform_Probes",
       "Word_Field"
    ]
  val _ = if sort_strings delta = sort_strings (Context.theory_long_name base :: expected)
          then () else error ("Unexpected import " ^ commas delta)
  fun ax thy = map #1 (Theory.all_axioms_of thy)
  val extra = sort_strings (subtract (op =) (ax base) (ax here))
  val allowed = [
       "Abstract_Banach.real_field.banach_bases_def_raw",
       "Abstract_Banach.real_field.banach_def_raw",
       "Abstract_Banach.real_field.linearly_orderable_bases_def_raw",
       "Abstract_Banach.real_field.well_orderable_bases_def_raw",
       "Balanced_Kernel.beyond_def_raw",
       "Balanced_Kernel.block_space.kernel_def_raw",
       "Balanced_Kernel.block_space.vanishes_def_raw",
       "Balanced_Kernel.block_space_axioms_def",
       "Balanced_Kernel.block_space_def",
       "Banach_Premise.real_field.banach_on_def_raw",
       "Banach_Premise.real_field.cauchyV_def_raw",
       "Banach_Premise.real_field.completeV_def_raw",
       "Banach_Premise.real_field.function_bases_def_raw",
       "Banach_Premise.real_field.normed_def_raw",
       "Banach_Premise.real_field.tendsV_def_raw",
       "Block_Readings.block_readings.active_def_raw",
       "Block_Readings.block_readings.anchored_def_raw",
       "Block_Readings.block_readings.finite_tail_def_raw",
       "Block_Readings.block_readings.synthesis_def_raw",
       "Block_Readings.block_readings.witness_def_raw",
       "Block_Readings.block_readings_axioms_def",
       "Block_Readings.block_readings_def",
       "Block_Readings.word_field.balance_spaces_def_raw",
       "Block_Readings.word_field.balances_def_raw",
       "Block_Readings.word_field.classified_def_raw",
       "Bounded_Space.real_field.bounded_words_def_raw",
       "Consensus.agree_or_def_raw",
       "Consensus.consensus_def_raw",
       "Consensus.optimal_def_raw",
       "Consensus.unanimous_def_raw",
       "Coordinate_Parts.word_field.vpart_def_raw",
       "Coordinate_Parts.word_field.vproject_def_raw",
       "Enumeration.fresh_code_def_raw",
       "Equal_Slots.aligned_def_raw",
       "Equal_Slots.next_slots_def_raw",
       "Equal_Slots.observation_def_raw",
       "Equal_Slots.report_domain_def_raw",
       "Equal_Slots.slot_report_def_raw",
       "Equal_Slots.wide_def_raw",
       "Equivalence.real_field.bases_infinite_def_raw",
       "Few_Slots.slotted.nearby_def_raw",
       "Few_Slots.slotted.tied_def_raw",
       "Field_Sums.word_field.fsum_def_raw",
       "Field_Sums.word_field.push_sum_def_raw",
       "Finite_Centres.active_def_raw",
       "Finite_Centres.hamming_def",
       "Finite_Codes.before_code_def_raw",
       "Finite_Codes.code_order_def_raw",
       "Finite_Coordinates.word_field.coordinates_def_raw",
       "Finite_Coordinates.word_field.free_on_def_raw",
       "Finite_Coordinates.word_field.subspace_def_raw",
       "Finite_Coordinates.word_field.vlinear_def_raw",
       "Finite_Levels.level_code_def_raw",
       "Finite_Levels.level_def_raw",
       "Finite_Levels.level_pick_def_raw",
       "Finite_Levels.levels_finite_def_raw",
       "Finite_Levels.traces_def_raw",
       "Finite_Levels.visible_def_raw",
       "Finite_Ranks.distinguishing_test_def_raw",
       "Finite_Ranks.test_pick_def_raw",
       "Finite_Ranks.test_ranks_def_raw",
       "Finite_Spanning.word_field.finitely_spanned_def_raw",
       "Finite_Tally.tally_def_raw",
       "Finite_Tally.tally_ok_def_raw",
       "Hamel_Coordinates.vector_ops.coeffs_def_raw",
       "Hamming_Step.centres_def_raw",
       "Hamming_Step.chart_def_raw",
       "Hamming_Step.covers_def_raw",
       "Hamming_Step.mismatch_def_raw",
       "Least_Radius.radii_def_raw",
       "Linear_Space.vector_ops_axioms_def",
       "Linear_Space.vector_ops_def",
       "Linear_Space.word_field.combine_def_raw",
       "Linear_Space.word_field.finite_dimension_def_raw",
       "Linear_Space.word_field.hamel_def_raw",
       "Linear_Space.word_field.vector_structure_def_raw",
       "Linear_Space.word_field.vsubtraction_def_raw",
       "Magnitude.ordered_coefficients.mag_def_raw",
       "Mask_Words.word_field.mask_diff_def_raw",
       "Mask_Words.word_field.mask_host_def_raw",
       "Mask_Words.word_field.maskv_def_raw",
       "Mask_Words.word_field.passed_def_raw",
       "Minimum_Words.best_for_def_raw",
       "Minimum_Words.economical_def_raw",
       "Minimum_Words.length_bound_def_raw",
       "Minimum_Words.short_answer_def_raw",
       "Minimum_Words.word_selector_def_raw",
       "Order_Arithmetic.ordered_coefficients.quotientK_def_raw",
       "Ordered_Span.vector_ops.earlier_def_raw",
       "Ordered_Span.vector_ops.retained_def_raw",
       "Ordered_Span.vector_ops.spanned_def_raw",
       "Ordered_Tests.earliest_def_raw",
       "Ordered_Tests.isolates_def_raw",
       "Ordered_Tests.tests_def_raw",
       "Ordered_Tests.wo_set_def_raw",
       "Ordinal_Select.pulled_def_raw",
       "Point_Operations.word_field.point_add_def_raw",
       "Point_Operations.word_field.point_mul_def_raw",
       "Point_Space.word_field.nullv_def_raw",
       "Point_Space.word_field.smallv_def_raw",
       "Point_Space.word_field.unitv_def_raw",
       "Point_Space.word_field.vdiff_def_raw",
       "Point_Space.word_field.vplus_def_raw",
       "Point_Space.word_field.vscale_def_raw",
       "Point_Space.word_field.vsupp_def_raw",
       "Probe_Completion.probes.point_limit_def_raw",
       "Probe_Completion.probes.stable_def_raw",
       "Rational_Digits.real_field.fraction_def_raw",
       "Rational_Digits.real_field.positive_bits_def_raw",
       "Rational_Digits.real_field.whole_def_raw",
       "Repair_Slots.slotted.repair_def_raw",
       "Repair_Slots.slotted.slot_height_def_raw",
       "Row_Files.column_finite_def_raw",
       "Row_Files.cost_set_def_raw",
       "Row_Files.file_type_def_raw",
       "Row_Files.locations_def_raw",
       "Row_Files.placed_def_raw",
       "Row_Files.row_files_def_raw",
       "Row_Rank.word_field.local_reader_def_raw",
       "Row_Rank.word_field.singles_def_raw",
       "Row_Transfer.ordered_selection_def_raw",
       "Row_Transfer.power_selection_def_raw",
       "Scalar_Convergence.late_def_raw",
       "Scalar_Convergence.ordered_coefficients.cauchyK_def_raw",
       "Scalar_Convergence.ordered_coefficients.tendsK_def_raw",
       "Scalar_Limits.real_field.limK_def_raw",
       "Scalar_Limits.real_field.lower_tail_def_raw",
       "Scalar_Order.ordered_coefficients.lessK_def_raw",
       "Scalar_Order.ordered_coefficients_axioms_def",
       "Scalar_Order.ordered_coefficients_def",
       "Scalar_Suprema.ordered_coefficients.boundedK_def_raw",
       "Scalar_Suprema.ordered_coefficients.least_upper_def_raw",
       "Scalar_Suprema.ordered_coefficients.supK_def_raw",
       "Scalar_Suprema.ordered_coefficients.upperK_def_raw",
       "Scalar_Suprema.real_field_axioms_def",
       "Scalar_Suprema.real_field_def",
       "Signed_Levels.real_field.field_code_def_raw",
       "Signed_Levels.real_field.signed_bits_def_raw",
       "Signed_Levels.real_field.small_cuts_def_raw",
       "Slot_Decode.slotted.corrected_def_raw",
       "Slot_Decode.word_field.letter_def_raw",
       "Slot_Spaces.word_field.channel_def_raw",
       "Slot_Spaces.word_field.install_def_raw",
       "Slot_Spaces.word_field.put_def_raw",
       "Slot_Spaces.word_field.slot_space_def_raw",
       "Slot_Spaces.word_field.slot_spaces_def_raw",
       "Small_Views.first_copy_def_raw",
       "Small_Views.firsts_set_def_raw",
       "Small_Views.get_pair_def_raw",
       "Small_Views.pair_order_def_raw",
       "Small_Views.same_readings_def_raw",
       "Small_Views.view_index_def_raw",
       "Stage_Buckets.slotted.bucket_def_raw",
       "Stage_Buckets.slotted.defect_def_raw",
       "Stage_Buckets.slotted.defects_def_raw",
       "Stage_Buckets.slotted.uses_at_def_raw",
       "Stage_Buckets.slotted_axioms_def",
       "Stage_Buckets.slotted_def",
       "Sum_Probes.sum_space_def",
       "Tagged_Arrays.array_code_def_raw",
       "Tagged_Arrays.block_choice_def_raw",
       "Tagged_Arrays.coded_block_def_raw",
       "Tagged_Arrays.entry_def_raw",
       "Tagged_Arrays.read_right_def_raw",
       "Tagged_Arrays.rows_def_raw",
       "Tagged_Arrays.separate_blocks_def_raw",
       "Tagged_Arrays.tagged_def_raw",
       "Test_Matrices.word_field.read_back_def_raw",
       "Test_Matrices.word_field.table_of_def_raw",
       "Uniform_Probes.probes.bound_def_raw",
       "Uniform_Probes.probes.capped_def_raw",
       "Uniform_Probes.probes.probe_norm_def_raw",
       "Uniform_Probes.probes.readings_def_raw",
       "Uniform_Probes.probes_axioms_def",
       "Uniform_Probes.probes_def",
       "Word_Field.word_field.subK_def_raw",
       "Word_Field.word_field_def"
    ]
  val _ = if extra = allowed then () else error ("Definition check " ^ commas extra)
  fun belongs thy = member (op =) expected (Context.theory_long_name thy)
  val owned = filter belongs (Theory.ancestors_of here)
  fun facts thy = Global_Theory.dest_thms true (Context.parents_of thy) thy
  val exported = maps facts owned
  val thms = map (Thm.transfer here o snd) exported
  val _ = if null (Thm_Deps.all_oracles thms) andalso forall (null o Thm.hyps_of) thms then ()
          else error "Oracle dependency or local hypothesis in exported facts"
  val required = [
       "Abstract_Banach.real_field.abstract_to_function_bases",
       "Balanced_Kernel.block_space.kernel_banach",
       "Balanced_Kernel.block_space.kernel_classified",
       "Banach_Choice.real_field.Banach_bases_imply_AC",
       "Banach_Choice.real_field.Banach_bases_wellorder_all_sets",
       "Banach_Choice.real_field.Howard_Tachtsis_h",
       "Banach_Choice.real_field.linearly_orderable_implies_AC",
       "Block_Points.block_space.kernel_balances",
       "Block_Readings.block_readings.anchored_diff",
       "Block_Readings.block_readings.local_projection",
       "Block_Readings.block_readings.simultaneous_pins",
       "Block_Readings.block_readings.witness_independent",
       "Bounded_Space.real_field.bounded_banach",
       "Bounded_Space.real_field.has_masks",
       "Bounded_Space.real_field.has_slots",
       "Enumeration.power_wellorder",
       "Equal_Slots.align_slots",
       "Equivalence.real_field.AC_implies_Banach_bases",
       "Equivalence.real_field.Banach_equivalence",
       "Equivalence.real_field.Howard_Tachtsis_spanning",
       "Equivalence.real_field.formulation",
       "Explicit_Choice.explicit_Banach_choice",
       "Explicit_Choice.explicit_Banach_equivalence",
       "Few_Slots.slotted.nearby_clean_unique",
       "Finite_Levels.level_code_injective",
       "Finite_Spanning.word_field.finite_generation",
       "Function_Choice.real_field.function_bases_choice",
       "Function_Choice.real_field.function_bases_wellorder",
       "Function_Choice.real_field.has_kernels",
       "Hamel_Coordinates.vector_ops.hamel_coordinates",
       "Minimum_Words.heights_select_words",
       "Ordered_Span.vector_ops.retained_basis",
       "Ordinal_Select.word_field.ordinal_select",
       "Ordinal_Select.word_field.slot_selection",
       "Probe_Completion.probes.stable_banach",
       "Rational_Digits.real_field.fraction_between",
       "Repair_Slots.slotted.repaired",
       "Row_Files.charged_rows",
       "Row_Rank.word_field.independent_readings",
       "Row_Transfer.row_transfer",
       "Scalar_Limits.real_field.cauchy_converges",
       "Signed_Levels.real_field.signed_inj",
       "Slot_Decode.slotted.slotted_selects",
       "Space_Reduction.word_field.balanced_transversals",
       "Space_Reduction.word_field.function_spaces_choice",
       "Stage_Buckets.slotted.defect_above",
       "Stage_Buckets.slotted.defect_set",
       "Stage_Buckets.slotted.defects_fin",
       "Sum_Probes.sum_space.sum_levels",
       "Tagged_Arrays.power_from_blocks",
       "Test_Matrices.word_field.edits_le_rows",
       "Test_Matrices.word_field.power_from_masks"
    ]
  val missing = subtract (op =) (map (#1 o #1 o #1) exported) required
  val _ = if null missing andalso not (null thms) then ()
          else error ("Missing result " ^ commas missing)
  val target = @{prop "\<lbrakk>(((z0 \<in> K \<and> u1 \<in> K \<and> u1 \<noteq> z0) \<and>
     ((\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow> plusK(a, b) \<in> K) \<and>
     (\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow> multK(a, b) \<in> K)) \<and>
     (\<forall>a. a \<in> K \<longrightarrow> negK(a) \<in> K) \<and>
     (\<forall>a.
     a \<in> K \<longrightarrow> plusK(a, z0) = a)) \<and>
     (((\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow>
     plusK(a, b) = plusK(b, a)) \<and>
     (\<forall>a b c.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow>
     c \<in> K \<longrightarrow>
     plusK(plusK(a, b), c) = plusK(a, plusK(b, c)))) \<and>
     (\<forall>a.
     a \<in> K \<longrightarrow> plusK(a, negK(a)) = z0) \<and>
     (\<forall>a.
     a \<in> K \<longrightarrow> multK(a, u1) = a)) \<and>
     ((\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow> multK(a, b) = multK(b, a)) \<and>
     (\<forall>a b c.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow>
     c \<in> K \<longrightarrow>
     multK(multK(a, b), c) = multK(a, multK(b, c)))) \<and>
     (\<forall>a.
     a \<in> K \<longrightarrow>
     a \<noteq> z0 \<longrightarrow>
     (\<exists>b\<in>K. multK(a, b) = u1)) \<and>
     (\<forall>a b c.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow>
     c \<in> K \<longrightarrow>
     multK(a, plusK(b, c)) =
     plusK(multK(a, b), multK(a, c)))) \<and>
     (((\<forall>a b.
     leK(a, b) \<longrightarrow>
     a \<in> K \<and> b \<in> K) \<and>
     (\<forall>a. a \<in> K \<longrightarrow> leK(a, a))) \<and>
     (\<forall>a b c.
     leK(a, b) \<longrightarrow>
     leK(b, c) \<longrightarrow> leK(a, c)) \<and>
     (\<forall>a b.
     leK(a, b) \<longrightarrow>
     leK(b, a) \<longrightarrow> a = b)) \<and>
     ((\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow> leK(a, b) \<or> leK(b, a)) \<and>
     (\<forall>a b c.
     leK(a, b) \<longrightarrow>
     c \<in> K \<longrightarrow>
     leK(plusK(a, c), plusK(b, c)))) \<and>
     (\<forall>a b.
     leK(z0, a) \<longrightarrow>
     leK(z0, b) \<longrightarrow> leK(z0, multK(a, b))) \<and>
     leK(z0, u1);
     \<forall>S.
     S \<noteq> 0 \<and>
     (\<exists>a.
     a \<in> K \<and> (\<forall>x\<in>S. leK(x, a))) \<longrightarrow>
     (\<exists>a.
     (a \<in> K \<and> (\<forall>x\<in>S. leK(x, a))) \<and>
     (\<forall>b\<in>K.
     b \<in> K \<and> (\<forall>x\<in>S. leK(x, b)) \<longrightarrow>
     leK(a, b)));
     \<forall>V o P R N.
     (o \<in> V \<and>
     P \<in> V \<times> V \<rightarrow> V \<and>
     R \<in> K \<times> V \<rightarrow> V \<and>
     (\<forall>v\<in>V.
     P ` \<langle>v, o\<rangle> = v \<and>
     P ` \<langle>v, R ` \<langle>negK(u1), v\<rangle>\<rangle> =
     o \<and>
     R ` \<langle>u1, v\<rangle> = v \<and>
     R ` \<langle>z0, v\<rangle> = o) \<and>
     (\<forall>v\<in>V.
     \<forall>w\<in>V.
     P ` \<langle>v, w\<rangle> = P ` \<langle>w, v\<rangle> \<and>
     (\<forall>x\<in>V.
     P ` \<langle>P ` \<langle>v, w\<rangle>, x\<rangle> =
     P ` \<langle>v, P ` \<langle>w, x\<rangle>\<rangle>)) \<and>
     (\<forall>a\<in>K.
     R ` \<langle>a, o\<rangle> = o \<and>
     (\<forall>v\<in>V.
     (\<forall>w\<in>V.
     R ` \<langle>a, P ` \<langle>v, w\<rangle>\<rangle> =
     P `
     \<langle>R ` \<langle>a, v\<rangle>,
     R ` \<langle>a, w\<rangle>\<rangle>) \<and>
     (\<forall>b\<in>K.
     R ` \<langle>plusK(a, b), v\<rangle> =
     P `
     \<langle>R ` \<langle>a, v\<rangle>,
     R ` \<langle>b, v\<rangle>\<rangle> \<and>
     R ` \<langle>multK(a, b), v\<rangle> =
     R `
     \<langle>a, R ` \<langle>b, v\<rangle>\<rangle>)))) \<and>
     (N \<in> V \<rightarrow> K \<and>
     (\<forall>x\<in>V.
     leK(z0, N ` x) \<and>
     (N ` x = z0 \<longleftrightarrow> x = o)) \<and>
     (\<forall>x\<in>V.
     \<forall>y\<in>V.
     leK(N ` (P ` \<langle>x, y\<rangle>),
     plusK(N ` x, N ` y))) \<and>
     (\<forall>a\<in>K.
     \<forall>x\<in>V.
     N ` (R ` \<langle>a, x\<rangle>) =
     multK(if leK(z0, a) then a else negK(a), N ` x))) \<and>
     (\<forall>s\<in>nat \<rightarrow> V.
     (\<forall>\<epsilon>\<in>K.
     leK(z0, \<epsilon>) \<and>
     z0 \<noteq> \<epsilon> \<longrightarrow>
     (\<exists>k\<in>nat.
     \<forall>i\<in>nat.
     \<forall>j\<in>nat.
     k \<le> i \<longrightarrow>
     k \<le> j \<longrightarrow>
     leK(N `
     (P `
     \<langle>s ` i,
     R ` \<langle>negK(u1), s ` j\<rangle>\<rangle>),
     \<epsilon>))) \<longrightarrow>
     (\<exists>x\<in>V.
     \<forall>\<epsilon>\<in>K.
     leK(z0, \<epsilon>) \<and>
     z0 \<noteq> \<epsilon> \<longrightarrow>
     (\<exists>Na\<in>nat.
     \<forall>n\<in>nat.
     Na \<le> n \<longrightarrow>
     leK(N `
     (P `
     \<langle>s ` n,
     R ` \<langle>negK(u1), x\<rangle>\<rangle>),
     \<epsilon>)))) \<longrightarrow>
     \<not> (\<exists>B.
     Finite(B) \<and>
     B \<subseteq> V \<and>
     (\<forall>x\<in>V.
     \<exists>!c.
     c \<in>
     {x \<in> B \<rightarrow> K .
     Finite({i \<in> B . x ` i \<noteq> z0})} \<and>
     (THE z.
     \<exists>g.
     (g ` 0 = o \<and>
     (\<forall>x\<in>{i \<in> B .
     c ` i \<noteq> z0}.
     \<forall>s\<in>Pow
     ({i \<in> B . c ` i \<noteq> z0}).
     x \<notin> s \<longrightarrow>
     g ` cons(x, s) =
     (if g ` s \<in> V
then P ` \<langle>R ` \<langle>c ` x, x\<rangle>, g ` s\<rangle>
else g ` s))) \<and>
     g ` {i \<in> B . c ` i \<noteq> z0} = z) =
     x)) \<longrightarrow>
     (\<exists>B.
     B \<subseteq> V \<and>
     (\<forall>x\<in>V.
     \<exists>!c.
     c \<in>
     {x \<in> B \<rightarrow> K .
     Finite({i \<in> B . x ` i \<noteq> z0})} \<and>
     (THE z.
     \<exists>g.
     (g ` 0 = o \<and>
     (\<forall>x\<in>{i \<in> B . c ` i \<noteq> z0}.
     \<forall>s\<in>Pow
     ({i \<in> B . c ` i \<noteq> z0}).
     x \<notin> s \<longrightarrow>
     g ` cons(x, s) =
     (if g ` s \<in> V
     then P `
     \<langle>R ` \<langle>c ` x, x\<rangle>,
     g ` s\<rangle>
     else g ` s))) \<and>
     g ` {i \<in> B . c ` i \<noteq> z0} = z) =
     x))\<rbrakk>
\<Longrightarrow> \<forall>A.
     0 \<notin> A \<longrightarrow>
     (\<exists>f. f \<in> (\<Prod>X\<in>A. X))"}
  val actual = Logic.unvarify_global (Thm.prop_of @{thm explicit_Banach_choice})
  val _ = if actual aconv target then () else error "The explicit theorem changed"
  val foreign = filter_out (Sign.declared_const base) (Term.add_const_names actual [])
  val _ = if null foreign then () else error ("Unexpected constant " ^ commas foreign)
  val _ = if length (Logic.strip_imp_prems actual) = 3 then () else error "Wrong premise count"
  val iff_target = @{prop "\<lbrakk>(((z0 \<in> K \<and> u1 \<in> K \<and> u1 \<noteq> z0) \<and>
     ((\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow> plusK(a, b) \<in> K) \<and>
     (\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow> multK(a, b) \<in> K)) \<and>
     (\<forall>a. a \<in> K \<longrightarrow> negK(a) \<in> K) \<and>
     (\<forall>a.
     a \<in> K \<longrightarrow> plusK(a, z0) = a)) \<and>
     (((\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow>
     plusK(a, b) = plusK(b, a)) \<and>
     (\<forall>a b c.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow>
     c \<in> K \<longrightarrow>
     plusK(plusK(a, b), c) = plusK(a, plusK(b, c)))) \<and>
     (\<forall>a.
     a \<in> K \<longrightarrow> plusK(a, negK(a)) = z0) \<and>
     (\<forall>a.
     a \<in> K \<longrightarrow> multK(a, u1) = a)) \<and>
     ((\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow> multK(a, b) = multK(b, a)) \<and>
     (\<forall>a b c.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow>
     c \<in> K \<longrightarrow>
     multK(multK(a, b), c) = multK(a, multK(b, c)))) \<and>
     (\<forall>a.
     a \<in> K \<longrightarrow>
     a \<noteq> z0 \<longrightarrow>
     (\<exists>b\<in>K. multK(a, b) = u1)) \<and>
     (\<forall>a b c.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow>
     c \<in> K \<longrightarrow>
     multK(a, plusK(b, c)) =
     plusK(multK(a, b), multK(a, c)))) \<and>
     (((\<forall>a b.
     leK(a, b) \<longrightarrow>
     a \<in> K \<and> b \<in> K) \<and>
     (\<forall>a. a \<in> K \<longrightarrow> leK(a, a))) \<and>
     (\<forall>a b c.
     leK(a, b) \<longrightarrow>
     leK(b, c) \<longrightarrow> leK(a, c)) \<and>
     (\<forall>a b.
     leK(a, b) \<longrightarrow>
     leK(b, a) \<longrightarrow> a = b)) \<and>
     ((\<forall>a b.
     a \<in> K \<longrightarrow>
     b \<in> K \<longrightarrow> leK(a, b) \<or> leK(b, a)) \<and>
     (\<forall>a b c.
     leK(a, b) \<longrightarrow>
     c \<in> K \<longrightarrow>
     leK(plusK(a, c), plusK(b, c)))) \<and>
     (\<forall>a b.
     leK(z0, a) \<longrightarrow>
     leK(z0, b) \<longrightarrow> leK(z0, multK(a, b))) \<and>
     leK(z0, u1);
     \<forall>S.
     S \<noteq> 0 \<and>
     (\<exists>a.
     a \<in> K \<and> (\<forall>x\<in>S. leK(x, a))) \<longrightarrow>
     (\<exists>a.
     (a \<in> K \<and> (\<forall>x\<in>S. leK(x, a))) \<and>
     (\<forall>b\<in>K.
     b \<in> K \<and> (\<forall>x\<in>S. leK(x, b)) \<longrightarrow>
     leK(a, b)))\<rbrakk>
\<Longrightarrow> (\<forall>V o P R N.
     (o \<in> V \<and>
     P \<in> V \<times> V \<rightarrow> V \<and>
     R \<in> K \<times> V \<rightarrow> V \<and>
     (\<forall>v\<in>V.
     P ` \<langle>v, o\<rangle> = v \<and>
     P `
     \<langle>v,
     R ` \<langle>negK(u1), v\<rangle>\<rangle> =
     o \<and>
     R ` \<langle>u1, v\<rangle> = v \<and>
     R ` \<langle>z0, v\<rangle> = o) \<and>
     (\<forall>v\<in>V.
     \<forall>w\<in>V.
     P ` \<langle>v, w\<rangle> =
     P ` \<langle>w, v\<rangle> \<and>
     (\<forall>x\<in>V.
     P `
     \<langle>P ` \<langle>v, w\<rangle>,
     x\<rangle> =
     P `
     \<langle>v,
     P `
     \<langle>w, x\<rangle>\<rangle>)) \<and>
     (\<forall>a\<in>K.
     R ` \<langle>a, o\<rangle> = o \<and>
     (\<forall>v\<in>V.
     (\<forall>w\<in>V.
     R `
     \<langle>a,
     P ` \<langle>v, w\<rangle>\<rangle> =
     P `
     \<langle>R ` \<langle>a, v\<rangle>,
     R `
     \<langle>a, w\<rangle>\<rangle>) \<and>
     (\<forall>b\<in>K.
     R ` \<langle>plusK(a, b), v\<rangle> =
     P `
     \<langle>R ` \<langle>a, v\<rangle>,
     R `
     \<langle>b, v\<rangle>\<rangle> \<and>
     R ` \<langle>multK(a, b), v\<rangle> =
     R `
     \<langle>a,
     R `
     \<langle>b,
     v\<rangle>\<rangle>)))) \<and>
     (N \<in> V \<rightarrow> K \<and>
     (\<forall>x\<in>V.
     leK(z0, N ` x) \<and>
     (N ` x = z0 \<longleftrightarrow> x = o)) \<and>
     (\<forall>x\<in>V.
     \<forall>y\<in>V.
     leK(N ` (P ` \<langle>x, y\<rangle>),
     plusK(N ` x, N ` y))) \<and>
     (\<forall>a\<in>K.
     \<forall>x\<in>V.
     N ` (R ` \<langle>a, x\<rangle>) =
     multK
     (if leK(z0, a) then a else negK(a),
     N ` x))) \<and>
     (\<forall>s\<in>nat \<rightarrow> V.
     (\<forall>\<epsilon>\<in>K.
     leK(z0, \<epsilon>) \<and>
     z0 \<noteq> \<epsilon> \<longrightarrow>
     (\<exists>k\<in>nat.
     \<forall>i\<in>nat.
     \<forall>j\<in>nat.
     k \<le> i \<longrightarrow>
     k \<le> j \<longrightarrow>
     leK(N `
     (P ` \<langle>s ` i, R ` \<langle>negK(u1), s ` j\<rangle>\<rangle>),
     \<epsilon>))) \<longrightarrow>
     (\<exists>x\<in>V.
     \<forall>\<epsilon>\<in>K.
     leK(z0, \<epsilon>) \<and>
     z0 \<noteq> \<epsilon> \<longrightarrow>
     (\<exists>Na\<in>nat.
     \<forall>n\<in>nat.
     Na \<le> n \<longrightarrow>
     leK(N ` (P ` \<langle>s ` n, R ` \<langle>negK(u1), x\<rangle>\<rangle>),
     \<epsilon>)))) \<longrightarrow>
     \<not> (\<exists>A.
     Finite(A) \<and>
     A \<subseteq> V \<and>
     (\<forall>x\<in>V.
     \<exists>c\<in>{x \<in> A \<rightarrow>
     K .
     Finite({i \<in> A . x ` i \<noteq> z0})}.
     (THE z.
     \<exists>g.
     (g ` 0 = o \<and>
     (\<forall>x\<in>{i \<in> A . c ` i \<noteq> z0}.
     \<forall>s\<in>Pow({i \<in> A . c ` i \<noteq> z0}).
     x \<notin> s \<longrightarrow>
     g ` cons(x, s) =
     (if g ` s \<in> V
     then P `
     \<langle>R ` \<langle>c ` x, x\<rangle>,
     g ` s\<rangle>
     else g ` s))) \<and>
     g ` {i \<in> A . c ` i \<noteq> z0} = z) =
     x)) \<longrightarrow>
     (\<exists>B.
     B \<subseteq> V \<and>
     (\<forall>x\<in>V.
     \<exists>!c.
     c \<in>
     {x \<in> B \<rightarrow> K .
     Finite
     ({i \<in> B . x ` i \<noteq> z0})} \<and>
     (THE z.
     \<exists>g.
     (g ` 0 = o \<and>
     (\<forall>x\<in>{i \<in> B . c ` i \<noteq> z0}.
     \<forall>s\<in>Pow({i \<in> B . c ` i \<noteq> z0}).
     x \<notin> s \<longrightarrow>
     g ` cons(x, s) =
     (if g ` s \<in> V
     then P ` \<langle>R ` \<langle>c ` x, x\<rangle>, g ` s\<rangle>
     else g ` s))) \<and>
     g ` {i \<in> B . c ` i \<noteq> z0} = z) =
     x))) \<longleftrightarrow>
     (\<forall>A.
     0 \<notin> A \<longrightarrow>
     (\<exists>f. f \<in> (\<Prod>X\<in>A. X)))"}
  val iff_actual = Logic.unvarify_global (Thm.prop_of @{thm explicit_Banach_equivalence})
  val _ = if iff_actual aconv iff_target then () else error "The explicit equivalence changed"
  val extra = filter_out (Sign.declared_const base) (Term.add_const_names iff_actual [])
  val _ = if null extra then () else error ("Unexpected constant " ^ commas extra)
  val _ = if length (Logic.strip_imp_prems iff_actual) = 2 then () else error "Wrong equivalence premise count"
in
  writeln ("Audit passed for " ^ string_of_int (length owned) ^ " theories, " ^
    string_of_int (length thms) ^ " static facts, " ^
    string_of_int (length required) ^ " required theorems, " ^
    string_of_int (length allowed) ^ " definitional equations. No new nondefinitional axioms over ZF. " ^
    "Both expanded claims match their frozen targets and use only ZF constants.")
end
\<close>

end
