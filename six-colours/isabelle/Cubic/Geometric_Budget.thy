theory Geometric_Budget
  imports Path_Cover
begin

section \<open>Selecting thresholds before the support is known\<close>

lemma choose_tilt:
  fixes r :: real
  assumes r: "r<1"
  obtains d :: real where "0<d" "exp (2*d)^c * r < 1"
proof -
  let ?f = "\<lambda>d::real. exp (2*d)^c * r"
  have lim: "(?f \<longlongrightarrow> ?f 0) (at_right 0)" by (intro tendsto_intros)
  have "?f 0 < 1" using r by simp
  then have "eventually (\<lambda>d. ?f d < 1) (at_right 0)"
    using lim unfolding order_tendsto_iff by blast
  then obtain b where b: "0<b" "\<And>y. 0<y \<Longrightarrow> y<b \<Longrightarrow> ?f y < 1"
    unfolding eventually_at_right_field by blast
  show thesis by (intro that[of "b/2"] b(2)) (simp_all add: b(1))
qed

lemma geometric_budget:
  fixes r C :: real
  assumes rate: "0\<le>r" "r<1" and c: "0<c"
  obtains d e N where "0<d" "0<e" "firstN \<le> (N::nat)"
    "\<And>H. real c * (e/d) + (\<Sum>n\<in>{N..<H}. real c * ((exp (2*d)^c)^Suc n * (C*r^n))) < 1"
proof -
  obtain d where d: "0<d" "exp (2*d)^c*r < 1" by (rule choose_tilt[OF rate(2), of c])
  let ?t = "exp (2*d)^c"
  let ?f = "\<lambda>n. real c * (?t ^ Suc n * (C*r^n))"
  have one: "norm (?t*r) < 1" using d rate(1) by (simp add: abs_mult)
  have "summable (\<lambda>n. (real c * (?t*C)) * ((?t*r)^n))"
    by (intro summable_mult summable_geometric one)
  then have "summable ?f" by (simp add: power_mult_distrib ac_simps)
  then obtain M where small: "\<And>m n. M\<le>m \<Longrightarrow> norm (\<Sum>i\<in>{m..<n}. ?f i) < 1/2"
    unfolding summable_Cauchy by (meson half_gt_zero zero_less_one)
  let ?N = "max M firstN"
  let ?e = "d / (2 * real c)"
  have ce: "real c * (?e / d) = 1/2" using c d(1) by (simp add: field_simps)
  have b: "real c * (?e/d) + (\<Sum>n\<in>{?N..<H}. ?f n) < 1" for H
    using small[of ?N H, OF max.cobounded1] abs_ge_self[of "\<Sum>i\<in>{?N..<H}. ?f i"] by (simp only: ce real_norm_def)
  show thesis by (rule that[OF d(1) _ max.cobounded2 b]) (use c d(1) in auto)
qed

end
