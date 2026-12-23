section \<open>Dependency checks\<close>
theory Two_Steps_ZF_Audit imports Name_Test Clique_Review
begin

text \<open>Compare the imports and primitive axioms with the ZF theory
  itself. The only permitted extra entries are the named equations
  produced by the definitions in this session. Check the proofs of
  all 118 named lemmas and theorems, including the stated implications.\<close>

ML \<open>
  val checked = @{thms
    Clique_Algebra.dense_predense
    Clique_Algebra.misses_first
    Clique_Algebra.misses_below
    Clique_Algebra.single_algebra
    Clique_Order.undirectedD
    Clique_Order.clique_fin
    Clique_Order.clique_sub
    Clique_Order.clique_edge
    Clique_Order.clique_one
    Clique_Order.clique_empty
    Clique_Order.larger_iff
    Clique_Order.clique_is_order
    Clique_Order.add_one_vertex
    Clique_Order.together_span
    Clique_Review.review_clique_ccc
    Clique_Review.review_no_thinning
    Clique_Review.review_reverse_wf
    Clique_Review.review_clique_order
    Count_Regions.points_together
    Count_Regions.count_by_trace
    Count_Regions.completed_ccc
    Countable_Picks.pick_from_numbers
    Countable_Picks.pick_from_countable
    Countable_Picks.number_each
    Countable_Picks.DC_countable_union
    Finite_Images.named_in_both
    Finite_Images.new_label
    Finite_Images.label_growth
    Finite_Images.many_labels
    Finite_Labels.natural_pairing
    Finite_Labels.label_empty
    Finite_Labels.label_cons
    Finite_Labels.finite_listed
    Finite_Labels.label_natural
    Finite_Labels.label_unique
    Finite_Labels.numbered_by
    Finite_Labels.finite_labels
    Missing_Offers.finite_is_countable
    Missing_Offers.union_of_demands
    Missing_Offers.blocking_condition
    Missing_Offers.miss_collection
    More_Vertices.many_dense
    More_Vertices.large_dense
    More_Vertices.large_positive
    More_Vertices.forces_finite
    More_Vertices.forces_many
    Name_Test.part_region
    Name_Test.first_only
    Name_Test.parts_disjoint
    Name_Test.first_compatible
    Name_Test.part_hits
    Name_Test.parts_cover
    Name_Test.name_test
    Neighbours.prescribed
    Neighbours.countable_cons
    Neighbours.countable_plus_finite
    Neighbours.avoid_vertices
    Neighbours.clique_separative
    No_Injection.restrict_countable
    No_Injection.no_boolean_injection
    Possible_Values.positives_overlap
    Possible_Values.different_outputs
    Possible_Values.count_possible
    Possible_Values.ground_cover
    Region_Tools.req_refl
    Region_Tools.req_trans
    Region_Tools.together_sym
    Region_Tools.below_together
    Region_Tools.together_refl
    Region_Tools.perp_sub
    Region_Tools.perp_anti
    Region_Tools.sat_mono
    Region_Tools.sat_sub
    Region_Tools.sat_inc
    Region_Tools.perp_fixed
    Region_Tools.sat_region
    Region_Tools.region_sub
    Region_Tools.region_fixed
    Region_Tools.perp_region
    Region_Tools.least_region
    Region_Tools.perp_down
    Region_Tools.region_down
    Region_Tools.perp_disjoint
    Region_Tools.perp_top
    Region_Tools.bottom_region
    Region_Tools.top_region
    Region_Tools.meet_region
    Region_Tools.complement_top
    Region_Tools.join_region
    Region_Tools.regular_density
    Region_Tools.distribute_region
    Region_Tools.region_complement
    Region_Tools.distribution_all
    Region_Tools.complete_algebra
    Region_Tools.below_part
    Region_Tools.pos_iff
    Region_Tools.pos_region
    Region_Tools.pos_sub
    Region_Tools.pos_live
    Region_Tools.pos_order
    Region_Tools.principal_here
    Region_Tools.principal_positive
    Region_Tools.principal_below
    Region_Tools.common_part
    Region_Tools.part_is_dense
    Region_Tools.overlap_parts
    Region_Tools.parts_open
    Region_Tools.principal_reflects
    Trace_Bridge.support_for
    Trace_Bridge.bridge
    Two_Steps.point_in_meet
    Two_Steps.overlap_from_points
    Two_Steps.representatives
    Two_Steps.two_step_cover
    Vertex_Names.cell_region
    Vertex_Names.cell_keeps
    Vertex_Names.cell_decide
    Vertex_Names.countable_outputs}
  val _ =
    if Thm_Deps.has_skip_proof checked orelse
      not (null (Thm_Deps.all_oracles checked)) orelse
      exists (not o null o Thm.hyps_of) checked
    then error "A theorem has an unclosed hypothesis or uses a proof oracle"
    else ()
  val expected_defs = [
    "Clique_Algebra.local_miss_def_raw",
    "Clique_Algebra.requests_def_raw",
    "Clique_Algebra.strong_ccc_def_raw",
    "Clique_Order.clique_order_def_raw",
    "Clique_Order.cliques_def_raw",
    "Clique_Order.enlarges_def_raw",
    "Clique_Order.spans_def_raw",
    "Clique_Order.undirected_def_raw",
    "Countable_Picks.dependent_steps_def_raw",
    "Dense_Requests.number_dense_def_raw",
    "Dense_Requests.req_ccc_def_raw",
    "Dense_Requests.req_dense_def_raw",
    "Dense_Requests.req_open_def_raw",
    "Dense_Requests.request_order_def_raw",
    "Dense_Requests.together_def_raw",
    "Finite_Labels.label_list_def_raw",
    "More_Vertices.forced_set_def_raw",
    "More_Vertices.large_regions_def_raw",
    "More_Vertices.many_vertices_def_raw",
    "Name_Test.earlier_def_raw",
    "Name_Test.has_table_def_raw",
    "Name_Test.part_at_def_raw",
    "Neighbours.flexible_def_raw",
    "Possible_Values.possible_def_raw",
    "Possible_Values.single_row_def_raw",
    "Region_Tools.incl_order_def_raw",
    "Region_Tools.part_request_def_raw",
    "Region_Tools.perpendicular_def_raw",
    "Region_Tools.positives_def_raw",
    "Region_Tools.predense_def_raw",
    "Region_Tools.principal_part_def_raw",
    "Region_Tools.region_algebra_def_raw",
    "Region_Tools.region_sup_def_raw",
    "Region_Tools.regions_def_raw",
    "Region_Tools.saturated_def_raw",
    "Region_Tools.separative_order_def_raw",
    "Trace_Bridge.bridges_def_raw",
    "Trace_Bridge.trace_graph_def_raw",
    "Two_Steps.two_steps_def_raw",
    "Vertex_Names.all_outputs_def_raw",
    "Vertex_Names.injects_into_clique_def_raw",
    "Vertex_Names.named_so_far_def_raw"]
  fun ax_names thy = map #1 (Theory.all_axioms_of thy)
  val additions =
    subtract (op =) (ax_names @{theory ZF}) (ax_names @{theory})
  val _ = if sort_strings additions = expected_defs then ()
    else error ("Unexpected axioms beyond ZF or missing definitions. Got " ^
      commas (sort_strings additions))
  fun lineage thy = map Context.theory_long_name (Theory.ancestors_of thy)
  val ancestors = subtract (op =) (lineage @{theory ZF}) (lineage @{theory})
  val expected = ["ZF", "Clique_Algebra", "Clique_Order", "Clique_Review", "Count_Regions", "Countable_Picks", "Dense_Requests", "Finite_Images", "Finite_Labels", "Missing_Offers", "More_Vertices", "Name_Test", "Neighbours", "No_Injection", "Possible_Values", "Region_Tools", "Trace_Bridge", "Two_Steps", "Vertex_Names"]
  val _ = if sort_strings (map Long_Name.base_name ancestors) = sort_strings expected then ()
    else error ("Unexpected theories beyond ZF. Got " ^ commas ancestors)
  val _ = writeln ("Checked " ^ string_of_int (length checked) ^
    " results in ZF. No Choice import, proof oracle or open hypothesis.")
\<close>

end
