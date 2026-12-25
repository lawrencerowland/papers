theory ZF_Iteration_Audit
  imports
    ZF_Intervals
begin

section \<open>Project declarations and dependency checks\<close>

ML_val \<open>
let
  val inventory = [
    "ZF_Intervals.bounded_union",
    "ZF_Intervals.counted_union",
    "ZF_Intervals.stages.climb",
    "ZF_Intervals.stages.gap",
    "ZF_Intervals.stages.interval_cover",
    "ZF_Intervals.stages.interval_third",
    "ZF_Intervals.stages.next_pair",
    "ZF_Intervals.stages.next_works",
    "ZF_Intervals.stages.persist",
    "ZF_Intervals.stages.point_in",
    "ZF_Intervals.stages.select_after_bounds",
    "ZF_Two_Steps.choices_imply_products",
    "ZF_Two_Steps.counted_image",
    "ZF_Two_Steps.exact_test",
    "ZF_Two_Steps.fork_order",
    "ZF_Two_Steps.fork_size",
    "ZF_Two_Steps.fork_third",
    "ZF_Two_Steps.label_order",
    "ZF_Two_Steps.label_third",
    "ZF_Two_Steps.least_decision_in",
    "ZF_Two_Steps.products_imply_choices",
    "ZF_Two_Steps.row_test"]
  val expected = [
    "ZF_Intervals",
    "ZF_Two_Steps"]
  val session_prefix = "Choice_Iteration."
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
    "ZF_Intervals.stages.cutpoint_def_raw",
    "ZF_Intervals.stages.next_stage_def_raw",
    "ZF_Intervals.stages.ready_def_raw",
    "ZF_Intervals.stages_def",
    "ZF_Two_Steps.choices_def_raw",
    "ZF_Two_Steps.first_code_def_raw",
    "ZF_Two_Steps.least_decision_def_raw",
    "ZF_Two_Steps.ordered_top_def_raw",
    "ZF_Two_Steps.pair_le_def_raw",
    "ZF_Two_Steps.preden_def_raw",
    "ZF_Two_Steps.third_def_raw"]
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
