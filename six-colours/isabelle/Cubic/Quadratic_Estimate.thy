theory Quadratic_Estimate
  imports Off_Diagonal
begin

section \<open>Absence of a common bias is enough in second moment\<close>

lemma weighted_square_sum:
  fixes p :: "'w \<Rightarrow> real" and f :: "'e \<Rightarrow> 'w \<Rightarrow> real"
  assumes fin: "finite A" and nonneg: "\<And>w. 0 \<le> p w"
    and square: "\<And>e w. e\<in>A \<Longrightarrow> f e w ^ 2 \<le> 1"
    and cross: "\<And>e g. e\<in>A \<Longrightarrow> g\<in>A \<Longrightarrow> e\<noteq>g \<Longrightarrow>
       (\<Sum>w\<in>W. p w * (f e w * f g w)) = 0"
  shows "(\<Sum>w\<in>W. p w * (\<Sum>e\<in>A. f e w)^2) \<le> sum p W * real (card A)"
proof -
  let ?a = "\<lambda>e g. \<Sum>w\<in>W. p w * (f e w * f g w)"
  have diag: "?a e e \<le> sum p W" if e: "e\<in>A" for e
  proof (rule sum_mono)
    fix w
    have "p w * (f e w * f e w) \<le> p w * 1"
      by (rule mult_left_mono[OF _ nonneg]) (simp only: power2_eq_square[symmetric] square[OF e])
    then show "p w * (f e w * f e w) \<le> p w" by simp
  qed
  have lump: "(\<Sum>g\<in>A. ?a e g) \<le> sum p W" if e: "e\<in>A" for e
  proof -
    have "(\<Sum>g\<in>A-{e}. ?a e g) = 0" by (rule sum.neutral) (auto intro: cross[OF e])
    then show ?thesis by (subst sum.remove[OF fin e]) (simp add: diag[OF e])
  qed
  have "(\<Sum>w\<in>W. p w * (\<Sum>e\<in>A. f e w)^2) =
      (\<Sum>e\<in>A. \<Sum>w\<in>W. \<Sum>g\<in>A. p w * (f e w * f g w))"
    by (simp only: power2_eq_square sum_product, simp only: sum_distrib_left, rule sum.swap)
  also have "\<dots> = (\<Sum>e\<in>A. \<Sum>g\<in>A. ?a e g)"
    by (rule sum.cong[OF refl]) (rule sum.swap)
  also have "\<dots> \<le> (\<Sum>e\<in>A. sum p W)" by (rule sum_mono) (rule lump)
  also have "\<dots> = sum p W * real (card A)" by (simp add: mult.commute)
  finally show ?thesis .
qed

lemma absolute_trade:
  fixes t x :: real
  assumes t: "0<t"
  shows "abs x \<le> t + x^2 / t"
proof (cases "abs x\<le>t")
  case True
  have "0\<le>x^2/t" using t by simp
  then show ?thesis using True by linarith
next
  case False
  then have "abs x * t \<le> abs x * abs x" by (intro mult_left_mono) auto
  then have "abs x \<le> x^2/t" by (simp add: le_divide_eq t power2_eq_square[symmetric])
  then show ?thesis using t by linarith
qed

lemma weighted_absolute_sum:
  fixes p :: "'w \<Rightarrow> real" and z :: "'w \<Rightarrow> real"
  assumes nn: "\<And>w. 0\<le>p w" and t: "0<t"
     and l2: "(\<Sum>w\<in>W. p w * z w ^ 2) \<le> sum p W * D"
  shows "(\<Sum>w\<in>W. p w * abs (z w)) \<le> sum p W * (t + D/t)"
proof -
  have "(\<Sum>w\<in>W. p w * abs (z w)) \<le> (\<Sum>w\<in>W. p w * (t + z w ^ 2 / t))"
    by (intro sum_mono mult_left_mono absolute_trade nn t)
  also have "\<dots> = sum p W * t + (\<Sum>w\<in>W. p w * z w ^ 2) / t"
    by (simp add: distrib_left sum_distrib_right sum.distrib sum_divide_distrib)
  also have "\<dots> \<le> sum p W * t + (sum p W * D) / t"
    by (intro add_left_mono divide_right_mono l2 less_imp_le t)
  also have "\<dots> = sum p W * (t + D/t)" by (simp add: distrib_left)
  finally show ?thesis .
qed

end
