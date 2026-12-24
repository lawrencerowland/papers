theory Finite_Switches
  imports Level_Changes "HOL-Library.FSet"
begin

section \<open>Toggling an input and the effect on a finite set\<close>

definition toggle :: "'a \<Rightarrow> 'a fset \<Rightarrow> 'a fset" where
  "toggle i u = Abs_fset (changes (fset u) {i})"

lemma changes_finite:
  assumes "finite U"
  shows "finite (changes U {i})"
  by (rule finite_subset[of _ "insert i U"]) (use assms in auto)

lemma toggle_set [simp]: "fset (toggle i u) = changes (fset u) {i}"
  by (simp add: toggle_def Abs_fset_inverse changes_finite)

lemma toggle_twice [simp]: "toggle i (toggle i u) = u"
  by (rule fset_inject[THEN iffD1]) simp

end
