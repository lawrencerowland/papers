theory Check_Boards
  imports Copy_Columns
begin

section \<open>Checks on dependencies, hypotheses and premises\<close>

ML \<open>
val _ =
 let
  val results = @{thms matching_family_exists simple_grid six_colours regular_good
    regular_action same_grid copy_columns six_buttons}
  val _ = if null (Thm_Deps.all_oracles results)
    then writeln "No oracles in the closing results"
    else error (Pretty.string_of (Thm_Deps.pretty_thm_oracles @{context} results))
  val _ = if forall (null o Thm.hyps_of) results
    then writeln "All closing results have empty hypothesis contexts"
    else error "Unexpected hypothesis"
  val _ = if forall (fn t => Thm.nprems_of t = 0) results
    then writeln "No premises in the closing results"
    else error "Unexpected premise"
 in () end
\<close>

end
