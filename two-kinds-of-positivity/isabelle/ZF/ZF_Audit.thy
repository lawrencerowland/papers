theory ZF_Audit
  imports
    ZF_Choice
    ZF_Multiple
    ZF_Omitted
    ZF_Disjoint_Choices
begin

section \<open>Project declarations and dependency checks\<close>

ML_val \<open>
let
  val inventory = [
    "ZF_Branches.extend_branch",
    "ZF_Branches.finite_indexed_union",
    "ZF_Branches.finite_levels",
    "ZF_Branches.level_exists",
    "ZF_Choice.bounded_width_choice",
    "ZF_Choice.narrow_at",
    "ZF_Choice.narrower",
    "ZF_Choice.recurring_coordinate",
    "ZF_Disjoint_Choices.disjoint_choices",
    "ZF_Disjoint_Choices.least_decision_in",
    "ZF_Label_Order.label_order.agree",
    "ZF_Label_Order.label_order.farther",
    "ZF_Label_Order.label_order.grows",
    "ZF_Label_Order.label_order.no_filter",
    "ZF_Label_Order.label_order.node",
    "ZF_Label_Order.label_order.node_desc",
    "ZF_Label_Order.label_order.nonempty_order",
    "ZF_Label_Order.label_order.ordered",
    "ZF_Label_Order.label_order.requests_dense",
    "ZF_Label_Order.label_order.step_antisym",
    "ZF_Label_Order.label_order.step_iff",
    "ZF_Label_Order.label_order.step_refl",
    "ZF_Label_Order.label_order.step_trans",
    "ZF_Label_Order.label_order.wide",
    "ZF_Multiple.ma_failure_implies_multiple",
    "ZF_Multiple.project_rows",
    "ZF_Multiple.seen_ok",
    "ZF_Omitted.omitted.no_ccc",
    "ZF_Omitted.omitted.orbit_disjoint",
    "ZF_Omitted.omitted.same_answers",
    "ZF_Sparse.finite_countable",
    "ZF_Sparse.finite_image_lepoll",
    "ZF_Sparse.label_order.arbitrarily_high",
    "ZF_Sparse.label_order.narrow",
    "ZF_Sparse.label_order.sparse_labels",
    "ZF_Width.bounded_union",
    "ZF_Width.first_row_ok",
    "ZF_Width.isolated_entry",
    "ZF_Width.recurring_value"]
  val expected = [
    "ZF_Branches",
    "ZF_Choice",
    "ZF_Disjoint_Choices",
    "ZF_Label_Order",
    "ZF_Multiple",
    "ZF_Omitted",
    "ZF_Sparse",
    "ZF_Width"]
  val session_prefix = "Shortlists_ZF."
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
  val expected_defs = [
    "ZF_Choice.narrowed_def_raw",
    "ZF_Disjoint_Choices.first_code_def_raw",
    "ZF_Disjoint_Choices.least_decision_def_raw",
    "ZF_Label_Order.advances_def_raw",
    "ZF_Label_Order.branch_def_raw",
    "ZF_Label_Order.countable_chain_condition_def_raw",
    "ZF_Label_Order.dense_requests_def_raw",
    "ZF_Label_Order.ht_def_raw",
    "ZF_Label_Order.label_def_raw",
    "ZF_Label_Order.label_order.nodes_def_raw",
    "ZF_Label_Order.label_order.requests_def_raw",
    "ZF_Label_Order.label_order.steps_def_raw",
    "ZF_Label_Order.label_order_def",
    "ZF_Label_Order.ma_countable_def_raw",
    "ZF_Label_Order.meets_directed_def_raw",
    "ZF_Label_Order.opposite_def_raw",
    "ZF_Multiple.seen_def_raw",
    "ZF_Multiple.selections_def_raw",
    "ZF_Omitted.omitted_def",
    "ZF_Sparse.label_order.layer_def_raw",
    "ZF_Width.first_row_def_raw",
    "ZF_Width.isolates_def_raw",
    "ZF_Width.long_rows_def_raw"]
  fun ax_names thy = map #1 (Theory.all_axioms_of thy)
  val added = subtract (op =) (ax_names @{theory ZF}) (ax_names @{theory})
  val _ = if sort_strings added = expected_defs then ()
          else error ("Unexpected axioms beyond ZF or missing definitions " ^ commas (sort_strings added))
  fun lineage thy = map Context.theory_long_name (Theory.ancestors_of thy)
  val base = subtract (op =) (lineage @{theory ZF}) (lineage @{theory})
  val _ = if sort_strings (map Long_Name.base_name base) = sort_strings ("ZF" :: expected)
          then () else error ("Unexpected ancestor beyond ZF " ^ commas base)
in
  writeln ("Checked " ^ string_of_int (length inventory) ^ " named source declarations and " ^
    string_of_int (length checked) ^ " static facts in " ^ string_of_int (length own) ^
    " project theories. No proof oracles or open hypotheses.")
end
\<close>

end
