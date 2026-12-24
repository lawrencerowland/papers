theory Proof_Dependencies
  imports
    Weak_Continuity
    "Weyl_Transport.Equivariant_Readings"
    "Weyl_Examples.Inspection_Budget"
    "Weyl_Examples.Maximum_Is_Too_Small"
    "Weyl_Examples.Recovery_At_Limits"
begin

section \<open>Read-only inspection of the dependencies of all project facts\<close>

text \<open>The project prefix selects our ancestor theories. Each theory contributes
  the static facts it adds to its direct parents. The inspection fails if it
  finds any oracle dependency, including a skipped proof.\<close>

ML_val \<open>
let
  fun own thy = String.isPrefix "Weyl_" (Context.theory_long_name thy)
  fun local_facts thy = Global_Theory.dest_thms true (Context.parents_of thy) thy |> map (Thm.transfer thy o snd)
  val checked = filter own (Context.ancestors_of @{theory})
  val facts = maps local_facts checked
in
  if length checked <> 59 orelse null facts then
    error ("Expected 59 project theories, found " ^ string_of_int (length checked))
  else if null (Thm_Deps.all_oracles facts) then
    writeln ("Checked oracle dependencies across " ^ string_of_int (length checked) ^ " project theories.")
  else error "A project fact depends on an oracle"
end
\<close>

end
