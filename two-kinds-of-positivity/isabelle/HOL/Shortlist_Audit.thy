theory Shortlist_Audit
  imports
    Build_Column
    Column_Actions
    Compatible_Images
    Orbit_Bounds
    Retaining_Directions
    Two_Restrictions
    Young_Sums
    Threshold_Scores
    Large_Fixed_Group
    Cohen_Grid
    Small_Base
    Marked_Vertices
begin

section \<open>Project declarations and dependency checks\<close>

ML_val \<open>
let
  val inventory = [
    "Back_And_Forth.column.backward_step",
    "Back_And_Forth.column.exchange",
    "Back_And_Forth.column.extend_partial_iso",
    "Back_And_Forth.column.forth",
    "Back_And_Forth.column.fresh_leaf_motion",
    "Build_Column.add_star",
    "Build_Column.construct_column",
    "Cohen_Grid.vector_space.square_cannot_fit",
    "Column_Actions.action_on.closed",
    "Column_Actions.action_on.fixed",
    "Column_Actions.action_on.height",
    "Column_Actions.action_on.mul",
    "Column_Actions.action_on.preserves",
    "Column_Actions.action_on.transport",
    "Column_Actions.action_on.unit",
    "Column_Actions.column.adjoin_deep",
    "Column_Actions.column.enlarge_action",
    "Column_Actions.copies.act_space",
    "Column_Actions.copies.edge_local",
    "Column_Actions.copies.edge_sym",
    "Column_Actions.copies.include_copies",
    "Column_Actions.copies.original_exhibits",
    "Column_Actions.copies.space_ct",
    "Common_Refinement.common_refinement",
    "Common_Refinement.diagonal_window",
    "Common_Refinement.eventual_finite",
    "Common_Refinement.eventually_both",
    "Common_Refinement.limit_predecessor",
    "Common_Refinement.negligible_plus_two",
    "Common_Refinement.sum_budget",
    "Compatible_Images.agrees_on_overlap",
    "Compatible_Images.column.compatible_extension",
    "Compatible_Images.column.verdict_after_motion",
    "Compatible_Images.loc_mem",
    "Compatible_Images.shifted",
    "Coset_Elimination.perms_on.earlier_max",
    "Coset_Elimination.perms_on.lower_finite",
    "Coset_Elimination.perms_on.orthogonal_relations",
    "Coset_Elimination.perms_on.reduce_lower",
    "Coset_Elimination.perms_on.simultaneous_vanishing",
    "Coset_Relations.perms_on.minus_eq",
    "Coset_Relations.perms_on.peak_indicator",
    "Coset_Relations.perms_on.plain_sends",
    "Coset_Relations.perms_on.reorder",
    "Coset_Relations.perms_on.right_total",
    "Coset_Relations.perms_on.signed_sends",
    "Coset_Relations.perms_on.top_avoids_climb",
    "Countable_Diagrams.column.add_vertex",
    "Countable_Diagrams.column.countable_diagram",
    "Countable_Diagrams.column.no_loop",
    "Finite_Planes.finite_plane.cell_line",
    "Finite_Planes.finite_plane.cell_plane",
    "Finite_Planes.finite_plane.direction_ray",
    "Finite_Planes.finite_plane.distinct",
    "Finite_Planes.finite_plane.incidences",
    "Finite_Planes.finite_plane.line_count",
    "Finite_Planes.finite_plane.negative",
    "Finite_Planes.finite_plane.one_line",
    "Finite_Planes.finite_plane.plane_pencil",
    "Finite_Planes.finite_plane.ray_direction",
    "Finite_Planes.finite_plane.ray_inj",
    "Finite_Planes.finite_plane.zero",
    "Finite_Planes.finite_plane.zero_in",
    "Increasing_Records.later_ge",
    "Increasing_Records.later_implication",
    "Increasing_Records.records.initial",
    "Increasing_Records.records.later_trans",
    "Increasing_Records.records.next_profile",
    "Increasing_Records.records.record_sequence",
    "Increasing_Records.records.stage",
    "Increasing_Records.records.upper_record",
    "Large_Fixed_Group.perms_on.average_invariant",
    "Large_Fixed_Group.perms_on.fixed_on_many_letters",
    "Large_Fixed_Group.perms_on.signs_constant",
    "Long_Chains.initial_rec",
    "Long_Chains.long_chain",
    "Long_Chains.together_union",
    "Marked_Vertices.last_mark",
    "Marked_Vertices.orbit_graph.equivariant",
    "Marked_Vertices.orbit_graph.orbit_extension",
    "Marked_Vertices.orbit_graph.orbit_invariant",
    "Marked_Vertices.orbit_graph.reflects",
    "Orbit_Bounds.factor_image",
    "Orbit_Bounds.motion_action.fixed_tail",
    "Orbit_Bounds.motion_action.orbit_stable",
    "Orbit_Bounds.motion_action.small_orbit",
    "Orbit_Bounds.motion_action.unique_transport",
    "Plane_Groups.plus_cell",
    "Plane_Groups.zero_cell",
    "Retaining_Directions.cell_sub",
    "Retaining_Directions.choose_maximal",
    "Retaining_Directions.direct_sum_inj",
    "Retaining_Directions.direct_sum_sum",
    "Retaining_Directions.enlarge_subgroup",
    "Retaining_Directions.equal_fibre_vector",
    "Retaining_Directions.finite_plane.embedded_plane_met",
    "Retaining_Directions.no_missed_plane",
    "Retaining_Directions.nonzero_on_smaller",
    "Retaining_Directions.orbit_set_nonzero",
    "Retaining_Directions.pencil.vector_sum_lines",
    "Retaining_Directions.safe_refinements",
    "Retaining_Directions.translation_sum",
    "Retaining_Directions.vanish_on_larger",
    "Small_Base.half_base",
    "Small_Base.single_meeting",
    "Square_Actions.even_half",
    "Square_Actions.left_sum_swap",
    "Square_Actions.negative_swap",
    "Square_Actions.part_comp",
    "Square_Actions.part_finite",
    "Square_Actions.part_id",
    "Square_Actions.part_swap",
    "Square_Actions.right_sum_swap",
    "Square_Actions.same_fibre",
    "Square_Actions.sum_after_involution",
    "Square_Actions.transport_swap",
    "Support_Refinement.support_records.common_support",
    "Support_Refinement.support_records.compare",
    "Support_Refinement.support_records.restrict_early",
    "Threshold_Scores.matrix_bound",
    "Threshold_Scores.positive_part_bound",
    "Threshold_Scores.signed_level_bound",
    "Threshold_Scores.square_sum",
    "Two_Restrictions.requirements.after_one",
    "Two_Restrictions.requirements.at_most_two",
    "Two_Restrictions.requirements.constant_part",
    "Two_Restrictions.test_satisfies",
    "Two_Restrictions.two_can_be_needed",
    "Word_Colours.big_colour",
    "Word_Colours.climb_first",
    "Word_Colours.earlier_irrefl",
    "Word_Colours.earlier_trans",
    "Word_Colours.fewer_colours",
    "Word_Colours.first_motion",
    "Young_Sums.tableau.alternating_sum_zero",
    "Young_Sums.tableau.col_flip",
    "Young_Sums.tableau.fixed_sum_vanishes",
    "Young_Sums.tableau.identity_coefficient",
    "Young_Sums.tableau.row_flip",
    "Young_Sums.tableau.signed_zero",
    "Young_Sums.tableau.single_unsigned",
    "Young_Sums.tableau.unique_identity",
    "Young_Sums.tableau.unsigned_zero"]
  val expected = [
    "Back_And_Forth",
    "Build_Column",
    "Cohen_Grid",
    "Column_Actions",
    "Common_Refinement",
    "Compatible_Images",
    "Coset_Elimination",
    "Coset_Relations",
    "Countable_Diagrams",
    "Finite_Planes",
    "Increasing_Records",
    "Large_Fixed_Group",
    "Long_Chains",
    "Marked_Vertices",
    "Orbit_Bounds",
    "Plane_Groups",
    "Retaining_Directions",
    "Small_Base",
    "Square_Actions",
    "Support_Refinement",
    "Threshold_Scores",
    "Two_Restrictions",
    "Word_Colours",
    "Young_Sums"]
  val session_prefix = "Shortlists."
  val own = filter (String.isPrefix session_prefix o Context.theory_long_name)
              (Context.ancestors_of @{theory})
  val names = sort_strings (map (Long_Name.base_name o Context.theory_long_name) own)
  val _ = if names = expected then () else error ("Unexpected project theories " ^ commas names)
  fun facts thy = Global_Theory.dest_thms true (Context.parents_of thy) thy
  val items = maps facts own
  val present = map (#1 o #1 o #1) items
  val missing = subtract (op =) present inventory
  val _ = if null missing then () else error ("Missing declared results " ^ commas missing)
  val checked = map (Thm.transfer @{theory} o snd) items
  val _ = if not (null checked) andalso null (Thm_Deps.all_oracles checked) andalso
               not (exists (not o null o Thm.hyps_of) checked) then ()
          else error "A project fact has an oracle dependency or an open hypothesis"
in
  writeln ("Checked " ^ string_of_int (length inventory) ^ " named source declarations and " ^
    string_of_int (length checked) ^ " static facts in " ^ string_of_int (length own) ^
    " project theories. No proof oracles or open hypotheses.")
end
\<close>

end
