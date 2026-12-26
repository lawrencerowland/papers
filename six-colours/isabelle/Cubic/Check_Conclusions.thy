theory Check_Conclusions
  imports Cubic_Growth
begin

section \<open>Checks on proof dependencies and open hypotheses\<close>

ML \<open>
val _ =
 let
  val results = @{thms tree_obstruction finite_counterexample finite_lattice_moves
    cubic_obstruction no_cubic_mean higher_lattices transitive_example cubic_counterexample}
  val _ = if null (Thm_Deps.all_oracles results)
    then writeln "No oracles in the closing results"
    else error (Pretty.string_of (Thm_Deps.pretty_thm_oracles @{context} results))
  val _ = if forall (null o Thm.hyps_of) results
    then writeln "All closing results have empty hypothesis contexts"
    else error "Unexpected hypothesis"
  val _ = if map Thm.nprems_of results = [0,0,0,0,0,1,0,0]
    then writeln "The sole premise is the dimension bound for the higher lattice theorem"
    else error "Unexpected premise count"
 in () end
\<close>

end
