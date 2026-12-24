theory Window_Distance
  imports Signal_Representation
begin

section \<open>The unit-valued distance on the fixed space of signals\<close>

definition distortion :: "signal \<Rightarrow> signal \<Rightarrow> real" where
  "distortion u v = Inf {M. 0 \<le> M \<and> holds u v M}"

lemma unit_holds: "holds u v 1"
  by (simp only: holds_def weyl_one) simp

lemma dist_floor:
  assumes h: "\<And>M. 0\<le>M \<Longrightarrow> holds u v M \<Longrightarrow> L\<le>M"
  shows "L\<le>distortion u v"
proof -
  have mem: "(1::real) \<in> {M. 0 \<le> M \<and> holds u v M}" by (simp add: unit_holds)
  show ?thesis unfolding distortion_def by (rule cInf_greatest) (use mem in blast, use h in auto)
qed

lemma dist_ceiling:
  assumes "0\<le>M" "holds u v M"
  shows "distortion u v \<le> M"
  unfolding distortion_def
  by (rule cInf_lower) (simp add: assms, rule bdd_belowI[where m=0], simp)

lemma dist_unit: "0 \<le> distortion u v" "distortion u v \<le> 1"
  by (rule dist_floor, assumption, rule dist_ceiling, simp, rule unit_holds)

lemma dist_window:
  assumes lt: "distortion u v < a"
  shows "\<exists>m>0. \<forall>t. real (hits (\<lambda>k. u (s,k) \<noteq> v (s,k)) t m) \<le> a * real m"
proof (rule ccontr)
  assume no: "\<not> (\<exists>m>0. \<forall>t. real (hits (\<lambda>k. u (s,k) \<noteq> v (s,k)) t m) \<le> a * real m)"
  have "a \<le> distortion u v"
  proof (rule dist_floor)
    fix M
    assume h: "holds u v M"
    have cost: "weyl_le (\<lambda>k. u (s,k) \<noteq> v (s,k)) M" using h unfolding holds_def by (rule spec)
    show "a\<le>M" using cost no unfolding weyl_le_def by (meson not_le)
  qed
  with lt show False by simp
qed

lemma dist_attained: "holds u v (distortion u v)"
  unfolding holds_def weyl_le_def by (intro allI impI, rule dist_window, assumption)

lemma dist_le_iff:
  "distortion u v \<le> M \<longleftrightarrow> 0 \<le> M \<and> holds u v M"
proof
  assume h: "distortion u v \<le> M"
  have nonneg: "0 \<le> M" by (rule order_trans[OF dist_unit(1) h])
  have good: "holds u v M" using dist_attained[of u v] unfolding holds_def
    by (meson weyl_mono h)
  show "0 \<le> M \<and> holds u v M" by (rule conjI[OF nonneg good])
next
  assume "0 \<le> M \<and> holds u v M"
  then show "distortion u v \<le> M" by (auto intro: dist_ceiling)
qed

context coded
begin

lemma pointwise_lower:
  assumes u: "B.legal U" and v: "B.legal V"
  shows "d x y \<le> distortion (encode x U) (encode y V)"
proof (rule dist_floor)
  fix M
  assume nn: "0\<le>M" and h: "holds (encode x U) (encode y V) M"
  have rb: "B.record_bound x U y V UNIV M" by (rule detect[OF nn u v h])
  show "d x y \<le> M" using rep u v rb unfolding B.faithful_def by blast
qed

theorem pointwise_matching:
  assumes f: "finite A"
  obtains e where "\<And>n. e n \<in> places F n" "B.optimal_flip x y A e"
     "\<And>U. B.legal U \<Longrightarrow> distortion (encode x U) (encode y (flip_at e U)) = d x y"
proof -
  obtain e where opt: "B.optimal_flip x y A e"
    using rep f unfolding B.faithful_def by blast
  have empty: "B.legal (\<lambda>_. {})" by (simp add: B.legal_def)
  have loc: "B.legal (flip_at e (\<lambda>_. {}))" using opt empty unfolding B.optimal_flip_def by blast
  have mem: "e n \<in> places F n" for n
    using loc unfolding B.legal_def flip_at_def changes_def by auto
  have eq: "distortion (encode x U) (encode y (flip_at e U)) = d x y"
    if u: "B.legal U" for U
  proof -
    have v: "B.legal (flip_at e U)" and rb: "B.record_bound x U y (flip_at e U) UNIV (d x y)"
      using opt u unfolding B.optimal_flip_def by blast+
    have nonneg: "0 \<le> d x y" by (rule B.pos)
    show ?thesis by (rule order_antisym[OF dist_ceiling[OF nonneg express[OF nonneg rb]]
         pointwise_lower[OF u v]])
  qed
  show thesis by (rule that[OF mem opt eq])
qed

end
end
