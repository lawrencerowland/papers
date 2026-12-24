theory Continuous_Tables
  imports Continuous_Records "Weyl_Geometry.Uniform_GH"
begin

section \<open>From analytic strict sublevels to continuous metric tables\<close>

theorem metric_approximation:
  assumes d: "unit_pseudometric d" and a: "analytic_input d"
  obtains A where
    "\<And>k u v. continuous_on UNIV (\<lambda>x. model A k x u v)"
    "\<And>x y k. 0<k \<Longrightarrow> gh (model A k x) (model A k y) =
        (if x=y then 0 else max (1/real k) (d x y))"
    "\<And>x y k. 0<k \<Longrightarrow> abs (gh (model A k x) (model A k y) - d x y) \<le> 1/real k"
    "\<And>x y. ((\<lambda>n. gh (model A (Suc n) x) (model A (Suc n) y)) \<longlongrightarrow> d x y) sequentially"
proof -
  obtain A where t: "sublevel_trees d A" using simultaneous_trees[OF a] by blast
  have cont: "continuous_on UNIV (\<lambda>x. model A k x u v)" for k u v
  proof -
    obtain n where e: "\<And>x y. front n x=front n y \<Longrightarrow> model A k x u v=model A k y u v"
      using finite_dependence[where A=A and k=k and u=u and v=v] by blast
    show ?thesis by (rule by_prefix_continuous[OF e])
  qed
  have bound: "abs (gh (model A k x) (model A k y) - d x y) \<le> 1/real k" if k: "0<k" for x y k
    using uniform_error[OF d t k, where x=x and y=y] by linarith
  show thesis
  proof (rule that[of A])
    show "\<And>k u v. continuous_on UNIV (\<lambda>x. model A k x u v)" by (rule cont)
    show "\<And>x y k. 0<k \<Longrightarrow> gh (model A k x) (model A k y) =
        (if x=y then 0 else max (1/real k) (d x y))" by (rule exact_floor[OF d t])
    show "\<And>x y k. 0<k \<Longrightarrow> abs (gh (model A k x) (model A k y) - d x y) \<le> 1/real k" by (rule bound)
    fix x y
    show "((\<lambda>n. gh (model A (Suc n) x) (model A (Suc n) y)) \<longlongrightarrow> d x y) sequentially"
    proof (rule LIMSEQ_I)
    fix e::real assume p: "0<e"
    obtain n where n: "inverse (real (Suc n)) < e" using reals_Archimedean[OF p] by blast
    show "\<exists>N. \<forall>m\<ge>N. norm (gh (model A (Suc m) x) (model A (Suc m) y) - d x y)<e"
    proof (rule exI[of _ n], intro allI impI)
      fix m assume m: "m\<ge>n"
      have "1 / real (Suc m) \<le> inverse (real (Suc n))"
        unfolding inverse_eq_divide by (rule divide_left_mono) (use m in auto)
      then show "norm (gh (model A (Suc m) x) (model A (Suc m) y) - d x y)<e"
        using bound[of "Suc m" x y] n by (simp only: real_norm_def) (meson le_less_trans zero_less_Suc)
    qed
    qed
  qed
qed
end
