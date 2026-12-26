theory Rejection_Cost
  imports Reflection
begin

section \<open>Stationarity and the cost of rejections\<close>

context reflecting
begin

lemma balance_sum:
  "(\<Sum>s\<in>W. p s * (kernel s a * f (T s a))) =
   (\<Sum>u\<in>W. p u * (kernel u (rv a) * f u))"
proof -
  let ?A = "(\<lambda>s. T s a) ` W"
  have "(\<Sum>s\<in>W. p s * (kernel s a * f (T s a))) =
      (\<Sum>u\<in>?A. p u * (kernel u (rv a) * f u))"
    by (subst sum.reindex[OF inj_on_subset[OF reidx subset_UNIV]])
       (simp only: o_def mult.assoc[symmetric] balance[where a=a])
  also have "\<dots> = (\<Sum>u\<in>W. p u * (kernel u (rv a) * f u))"
  proof (rule sum.mono_neutral_cong)
    show "finite W" "finite ?A" by (simp_all add: W_fin)
    fix u
    show "u\<in>?A-W \<Longrightarrow> p u * (kernel u (rv a) * f u) = 0" by (simp add: outside)
    show "u\<in>?A\<inter>W \<Longrightarrow> p u * (kernel u (rv a) * f u) = p u * (kernel u (rv a) * f u)"
      by simp
    assume u: "u\<in>W-?A"
    have "T u (rv a) \<notin> W" using u undo[of u "rv a"] invol[of a] by force
    then have "p (T u (rv a)) = 0" by (rule outside)
    then show "p u * (kernel u (rv a) * f u) = 0"
      by (simp only: mult.assoc[symmetric] balance[of u "rv a"] mult_zero_left)
  qed
  finally show ?thesis .
qed

sublocale chain: stationary W p T kernel
proof
  fix s a
  show "s\<in>W \<Longrightarrow> 0 \<le> p s" by (rule pos)
  show "(\<Sum>s\<in>W. p s) = 1" by (rule mass)
  show "0 \<le> kernel s a" by (rule kernel_nn)
  show "(\<Sum>a\<in>UNIV. kernel s a) = 1" by (rule kernel_one)
next
  fix f :: "'s \<Rightarrow> real"
  have "(\<Sum>s\<in>W. p s * (\<Sum>a\<in>UNIV. kernel s a * f (T s a))) =
        (\<Sum>a\<in>UNIV. \<Sum>s\<in>W. p s * (kernel s a * f (T s a)))"
    by (simp only: sum_distrib_left, rule sum.swap)
  also have "\<dots> = (\<Sum>s\<in>W. \<Sum>a\<in>UNIV. p s * (kernel s (rv a) * f s))"
    by (simp only: balance_sum, rule sum.swap)
  also have "\<dots> = (\<Sum>s\<in>W. p s * f s)"
  proof (rule sum.cong[OF refl])
    fix s
    have "(\<Sum>a\<in>UNIV. kernel s (rv a)) = 1"
      using sum.reindex_bij_betw[OF bij_rv, of "kernel s"] by (simp only: kernel_one)
    then show "(\<Sum>a\<in>UNIV. p s * (kernel s (rv a) * f s)) = p s * f s"
      by (simp only: sum_distrib_left[symmetric] sum_distrib_right[symmetric] mult_1_left)
  qed
  finally show "(\<Sum>s\<in>W. p s * (\<Sum>a\<in>UNIV. kernel s a * f (T s a))) = (\<Sum>s\<in>W. p s * f s)" .
qed

lemma reject_mean:
  assumes near: "\<And>a. (\<Sum>s\<in>W. abs (p s - p (T s a))) \<le> e"
  shows "(\<Sum>s\<in>W. p s * reject s) \<le> e"
proof -
  have cost: "(\<Sum>s\<in>W. p s * (q a - accepted s a)) \<le> q a * e" for a
  proof -
    have b: "p s * (q a - accepted s a) = q a * (p s - min (p s) (p (T s a)))" for s
      by (simp add: right_diff_distrib ac_weight mult.commute)
    have "(\<Sum>s\<in>W. p s * (q a - accepted s a)) \<le> (\<Sum>s\<in>W. q a * abs (p s - p (T s a)))"
      by (simp only: b, intro sum_mono mult_left_mono q_nn) (auto simp: min_def)
    also have "\<dots> \<le> q a * e"
      by (simp only: sum_distrib_left[symmetric], intro mult_left_mono near q_nn)
    finally show ?thesis .
  qed
  have "(\<Sum>s\<in>W. p s * reject s) = (\<Sum>a\<in>UNIV. \<Sum>s\<in>W. p s * (q a - accepted s a))"
    by (simp only: reject_def sum_distrib_left, rule sum.swap)
  also have "\<dots> \<le> (\<Sum>a\<in>UNIV. q a * e)" by (rule sum_mono) (rule cost)
  also have "\<dots> = e" by (simp only: sum_distrib_right[symmetric] q_one mult_1_left)
  finally show ?thesis .
qed

end

end
