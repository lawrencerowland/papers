theory Regular_Limit
  imports Regular_Bound
begin

lemma real_box_size:
  "real (card (samples_box n)) = (2*real n+1)^3"
  by (simp add: add.commute)

lemma shell_size:
  "real (card (shell_r n)) = (2*real n+3)^3 - (2*real n+1)^3"
proof -
  have le: "card (samples_box n) \<le> card (samples_box (Suc n))"
    by (rule card_mono[OF finite_samples_box samples_box_monotone])
  have "real (card (shell_r n)) = real (card (samples_box (Suc n))) - real (card (samples_box n))"
    by (simp only: shell_r_def card_Diff_subset[OF finite_samples_box samples_box_monotone]
        of_nat_diff[OF le])
  then show ?thesis by (simp only: real_box_size of_nat_Suc, simp add: algebra_simps)
qed

lemma regular_polynomial:
  fixes t::real
  assumes pos: "0 \<le> t"
  shows "((2*t+3)^3 - (2*t+1)^3)*(1+t) \<le> 26*(2*t+1)^3"
proof -
  have a: "0\<le>t*t" and b: "0\<le>t*t*t" by (intro mult_nonneg_nonneg pos)+
  show ?thesis using pos a b by (simp only: power3_eq_cube algebra_simps)
qed

lemma shell_ratio:
  "shell_fraction n \<le> 26 / (1+real n)"
  by (unfold shell_fraction_def, simp only: real_box_size shell_size,
    subst pos_le_divide_eq, simp, subst times_divide_eq_left, subst pos_divide_le_eq, simp, rule regular_polynomial) simp

lemma tending_down:
  "((\<lambda>n. (26::real) / (1 + real n)) \<longlongrightarrow> 0) sequentially"
  by (rule tendsto_divide_0[OF tendsto_const], rule filterlim_mono[OF _ at_top_le_at_infinity order_refl],
      rule filterlim_tendsto_add_at_top[OF tendsto_const filterlim_real_sequentially])

lemma regular_invariant:
  assumes g: "g\<in>standard_six"
  shows "((\<lambda>n. regular_mass n (image g ` A) - regular_mass n A) \<longlongrightarrow> 0) sequentially"
proof -
  have d: "abs (regular_mass n (image g ` A) - regular_mass n A) \<le> 26 / (1+real n)" for n
    by (rule order_trans[OF regular_deviation[OF g] shell_ratio])
  have off: "((\<lambda>n. - ((26::real) / (1+real n))) \<longlongrightarrow> 0) sequentially"
    using tendsto_minus[OF tending_down] by simp
  show ?thesis by (rule tendsto_sandwich[OF _ _ off tending_down],
    rule eventuallyI, rule minus_le_iff[THEN iffD2], rule abs_le_D2[OF d], rule eventuallyI, rule abs_le_D1[OF d])
qed

end
