section \<open>Dependency checks\<close>
theory Two_Steps_HOL_Audit imports Dense_Bridge
begin

text \<open>Compare with the standard HOL theory Countable_Set. HOL supplies
  classical choice for this external construction. The only permitted extra entries are the named equations
  produced by the definitions in the graph development. Check the proofs of
  all 9 named lemmas and theorems, including the stated implications.\<close>

ML \<open>
  val checked = @{thms
    Copy_Condition.swap_outside
    Copy_Condition.joined_Un
    Copy_Condition.mixed_clique
    Copy_Condition.amalgamate
    Dense_Bridge.old_refines
    Dense_Bridge.moved_patch
    Dense_Bridge.moved_refines
    Dense_Bridge.combined_valid
    Dense_Bridge.dense_bridge}
  val _ =
    if Thm_Deps.has_skip_proof checked orelse
      not (null (Thm_Deps.all_oracles checked)) orelse
      exists (not o null o Thm.hyps_of) checked
    then error "A theorem has an unclosed hypothesis or uses a proof oracle"
    else ()
  val expected_defs = [
    "Copy_Condition.combine_def_raw",
    "Copy_Condition.copy_of_def_raw",
    "Copy_Condition.joined_def_raw",
    "Copy_Condition.plain_def_raw",
    "Dense_Bridge.refines_def_raw",
    "Dense_Bridge.valid_patch_def_raw"]
  fun ax_names thy = map #1 (Theory.all_axioms_of thy)
  val additions =
    subtract (op =) (ax_names @{theory Countable_Set}) (ax_names @{theory})
  val _ = if sort_strings additions = expected_defs then ()
    else error ("Unexpected axioms beyond Countable_Set or missing definitions. Got " ^
      commas (sort_strings additions))
  fun lineage thy = map Context.theory_long_name (Theory.ancestors_of thy)
  val ancestors = subtract (op =) (lineage @{theory Countable_Set}) (lineage @{theory})
  val expected = ["Countable_Set", "Copy_Condition", "Dense_Bridge"]
  val _ = if sort_strings (map Long_Name.base_name ancestors) = sort_strings expected then ()
    else error ("Unexpected theories beyond Countable_Set. Got " ^ commas ancestors)
  val _ = writeln ("Checked " ^ string_of_int (length checked) ^
    " results relative to HOL-Library.Countable_Set. No proof oracle or open hypothesis.")
\<close>

end
