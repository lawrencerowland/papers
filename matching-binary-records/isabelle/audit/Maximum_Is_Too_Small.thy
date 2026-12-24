theory Maximum_Is_Too_Small
  imports No_Common_Bound
begin

section \<open>Two half-price links cannot be charged only their maximum\<close>

definition scaled_line :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "scaled_line x y = abs (real x - real y) / 2"

lemma two_edge_system:
  "priced_tree scaled_line (\<lambda>_. id) (\<lambda>_. {..<2}) (\<lambda>_. id) (\<lambda>_. id) (\<lambda>_. Suc) (\<lambda>_ _. 1/2)"
proof
  show "\<And>x y. 0 \<le> scaled_line x y" by (simp add: scaled_line_def)
  show "\<And>x. scaled_line x x = 0" by (simp add: scaled_line_def)
  show "\<And>x y. scaled_line x y = scaled_line y x" by (simp add: scaled_line_def abs_minus_commute)
  show "\<And>x y z. scaled_line x z \<le> scaled_line x y + scaled_line y z"
    unfolding scaled_line_def by (simp only: abs_if; auto; linarith)
  show "\<And>x y. x \<noteq> y \<Longrightarrow> eventually (\<lambda>n. id x \<noteq> id y) sequentially" by simp
  fix N b assume a: "follows (\<lambda>_. {..<2::nat}) (\<lambda>_. id) N b"
  have s: "b (Suc i) = b i" for i using a unfolding follows_def by simp
  have c: "b i = b 0" for i by (induction i) (simp_all add: s)
  have uniform: "\<forall>k. id (b k) = id (b 0) \<and> Suc (b k) = id (Suc (b 0))"
    unfolding id_apply by (metis c)
  show "\<exists>x y q. (\<forall>k. id (b k) = id x \<and> Suc (b k) = id y) \<and>
         ((\<lambda>_. 1/2) \<longlongrightarrow> q) sequentially \<and> scaled_line x y \<le> q"
    by (rule exI[of _ "b 0"], rule exI[of _ "Suc (b 0)"], rule exI[of _ "1/2"])
       (intro conjI uniform, simp_all add: scaled_line_def)
qed

theorem two_edge_undercharge:
  "ends_at {..<2} id Suc 0 2 \<and>
    (\<forall>i\<in>{..<2::nat}. scaled_line i (Suc i) \<le> 1/2) \<and>
    (\<Sum>i<2. scaled_line i (Suc i)) = scaled_line 0 2 \<and>
    1/2 < scaled_line 0 2"
proof -
  have e: "ends_at {..<2} id Suc 0 2"
    using telescope[where m=2 and f=id] unfolding ends_at_def by simp
  have f: "\<And>i. scaled_line i (Suc i) = 1/2" by (simp add: scaled_line_def)
  show ?thesis using e by (simp add: f, simp add: scaled_line_def)
qed

end
