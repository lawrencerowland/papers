theory Current_Scale
  imports Quadratic_Estimate
begin

section \<open>Routing multiplicity and length scale\<close>

definition routes :: nat where "routes = 4096"
definition degreeN :: nat where "degreeN = 1048576"
definition height :: "nat \<Rightarrow> nat" where "height n = 2048 ^ Suc n"
definition widthN :: "nat \<Rightarrow> real" where "widthN n = real routes ^ n"
definition bundleC :: real where "bundleC = real degreeN + 2048"

lemma routes_pos: "0<routes" by (simp add: routes_def)
lemma degree_pos: "0<degreeN" by (simp add: degreeN_def)
lemma height_pos [simp]: "0<height n" by (simp add: height_def)
lemma width_pos [simp]: "0<widthN n" by (simp add: widthN_def routes_def)
lemma bundle_pos [simp]: "0<bundleC" by (simp add: bundleC_def)

lemma card_estimate:
  assumes b: "card A \<le> routes ^ n * (degreeN + height n)"
  shows "real (card A) \<le> (widthN n)^2 * (bundleC * (1/2)^n)"
proof -
  have aux: "real degreeN \<le> real degreeN * (2048::real)^n"
    using mult_left_mono[OF one_le_power[where a="2048::real" and n=n], of "real degreeN"]
    by simp
  have h: "real (degreeN + height n) \<le> bundleC * (2048::real)^n"
    using aux by (simp add: height_def bundleC_def distrib_right)
  have eq: "widthN n * (bundleC * 2048^n) = widthN n ^ 2 * (bundleC * (1/2)^n)"
  proof -
    have e: "widthN n * (1/2)^n = 2048 ^ n"
      unfolding widthN_def by (simp only: power_mult_distrib[symmetric]) (simp add: routes_def)
    have "widthN n ^ 2 * (bundleC * (1/2)^n) = widthN n * (bundleC * (widthN n * (1/2)^n))"
      by (simp add: power2_eq_square ac_simps)
    then show ?thesis by (simp only: e)
  qed
  have "real (card A) \<le> widthN n * real (degreeN + height n)"
    using of_nat_mono[OF b, where 'a=real] by (simp only: widthN_def of_nat_mult of_nat_power)
  also have "\<dots> \<le> widthN n * (bundleC * 2048^n)"
    by (intro mult_left_mono h less_imp_le width_pos)
  also have "\<dots> = widthN n ^ 2 * (bundleC * (1/2)^n)" by (rule eq)
  finally show ?thesis .
qed

lemma variance_scale:
  assumes b: "card A \<le> routes ^ n * (degreeN + height n)"
  shows "real (card A) / widthN n ^2 \<le> bundleC * (1/2)^n"
  using card_estimate[OF b] less_imp_neq[OF width_pos[of n], symmetric] by (simp add: divide_le_eq mult.commute)

lemma trade_scale:
  "(3/4::real)^n + (bundleC * (1/2)^n) / (3/4)^n \<le> (1 + bundleC) * decay^n"
proof -
  have "(3/4::real)^n + (bundleC * (1/2)^n) / (3/4)^n =
      (3/4)^n + bundleC * (2/3)^n"
    by (simp only: times_divide_eq_right[symmetric] power_divide[symmetric]) simp
  also have "\<dots> \<le> decay^n + bundleC * decay^n"
    by (intro add_mono mult_left_mono power_mono decay_range less_imp_le bundle_pos) simp_all
  finally show ?thesis by (simp add: distrib_right)
qed

end
