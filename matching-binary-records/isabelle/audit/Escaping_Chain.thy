theory Escaping_Chain
  imports "Weyl_Transport.Random_Inputs"
begin

section \<open>A finite level counterexample when the common bound is deleted\<close>

text \<open>The finite vertices are in one zero class. There is one more vertex, None,
at distance one from them. The edge at infinity is a loop.\<close>

definition end_cost :: "nat option \<Rightarrow> nat option \<Rightarrow> real" where
  "end_cost x y = (if (x=None) = (y=None) then 0 else 1)"

definition view :: "nat \<Rightarrow> nat option \<Rightarrow> nat" where
  "view n x = (case x of None \<Rightarrow> 2*n | Some i \<Rightarrow> min (2*n) i)"

definition truncate :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "truncate n i = min (2*n) i"

lemma separation:
  assumes "x\<noteq>y"
  shows "eventually (\<lambda>n. view n x \<noteq> view n y) sequentially"
proof -
  let ?k = "\<lambda>z. case z of None \<Rightarrow> 0 | Some i \<Rightarrow> i"
  have sep: "view n x \<noteq> view n y" if a: "max (?k x) (?k y) < n" for n
    using a assms by (cases x; cases y; auto simp: view_def min_def; presburger)
  show ?thesis using eventually_gt_at_top[of "max (?k x) (?k y)"] by eventually_elim (rule sep)
qed

lemma along_chain:
  assumes a: "follows (\<lambda>n. {..2*n}) truncate N b" and le: "i\<le>j"
  shows "b i = truncate (N+i) (b j)"
  using le
proof (induction j rule: dec_induct)
  case base
  have "b i \<le> 2*(N+i)" using a unfolding follows_def by simp
  then show ?case by (simp add: truncate_def)
next
  case (step j)
  have e: "b j = truncate (N+j) (b (Suc j))" using a unfolding follows_def by metis
  show ?case using step e unfolding truncate_def
    by (auto simp: min_def split: if_splits; presburger)
qed

lemma all_infinite_branches:
  assumes a: "follows (\<lambda>n. {..2*n}) truncate N b"
  shows "\<exists>x y. (\<forall>i. truncate (N+i) (b i) = view (N+i) x \<and>
                truncate (N+i) (Suc (b i)) = view (N+i) y) \<and> end_cost x y=0"
proof (cases "\<forall>i. b i = 2*(N+i)")
  case True
  show ?thesis by (rule exI[of _ None], rule exI[of _ None])
    (simp add: True end_cost_def truncate_def view_def)
next
  case False
  have upper: "b i \<le> 2*(N+i)" for i using a unfolding follows_def by simp
  obtain j where j: "b j < 2*(N+j)" using upper False by (meson le_neq_implies_less)
  have eq: "b i = min (2*(N+i)) (b j)" for i
  proof (cases "i\<le>j")
    case True
    show ?thesis using along_chain[OF a True] unfolding truncate_def .
  next
    case False
    then have less: "j\<le>i" by simp
    show ?thesis using along_chain[OF a less] j less unfolding truncate_def
      by (auto simp: min_def split: if_splits; presburger)
  qed
  show ?thesis
  proof (rule exI[of _ "Some (b j)"], rule exI[of _ "Some (Suc (b j))"], intro conjI allI)
    fix i
    show "truncate (N+i) (b i) = view (N+i) (Some (b j))"
      using eq[of i] by (simp add: truncate_def view_def)
  next
    fix i
    show "truncate (N+i) (Suc (b i)) = view (N+i) (Some (Suc (b j)))"
      using eq[of i] by (auto simp: truncate_def view_def min_def split: if_splits; presburger)
  next
    show "end_cost (Some (b j)) (Some (Suc (b j))) = 0" by (simp add: end_cost_def)
  qed
qed

end
