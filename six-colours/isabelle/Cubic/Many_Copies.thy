theory Many_Copies
  imports Stationary_Axis
begin

section \<open>Separating countably many translated copies with thirteen tags\<close>

definition translateN :: "nat \<Rightarrow> nat" where
  "translateN j = 2^j + j"

definition grade :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "grade n j = (if j<n then 0 else if 11*Suc n \<le> j then 1 else 2 + j div (2^n))"

lemma grade_bound: "grade n j < 13"
proof -
  have h: "11 * Suc n \<le> 11 * 2^n" by (intro mult_le_mono2 Suc_leI less_exp)
  show ?thesis
    using h by (auto simp: grade_def div_less_iff_less_mult split: if_splits)
qed

lemma height_two: "height n = 2^(11 * Suc n)"
proof -
  have "2048 = (2::nat)^11" by simp
  then show ?thesis by (simp only: height_def power_mult)
qed

lemma small_translate: "j<n \<Longrightarrow> translateN j < 2^n"
proof -
  assume j: "j<n"
  have "2^j + j < (2::nat)^j + 2^j" using less_exp[of j] by simp
  also have "\<dots> = 2^Suc j" by simp
  also have "\<dots> \<le> 2^n" by (intro power_increasing Suc_leI j) simp
  finally show ?thesis unfolding translateN_def .
qed

lemma separated_translate:
  assumes "j<k"
  shows "2^j + translateN j \<le> translateN k"
proof -
  have "2^Suc j \<le> (2::nat)^k" by (intro power_increasing Suc_leI assms) simp
  then show ?thesis using assms by (simp add: translateN_def)
qed

lemma translate_inj: "translateN j = translateN k \<Longrightarrow> j=k"
  using separated_translate[of j k] separated_translate[of k j]
  by (cases "j<k", simp, cases "k<j") simp_all

lemma residue_of_sum:
  fixes n s x :: nat
  assumes "n dvd x"
  shows "(x+s) mod n = s mod n"
  using mod_add_left_eq[of x n s] dvd_imp_mod_0[OF assms] by simp

lemma recover_copy:
  assumes a: "x < height n" "y<height n"
    and b: "2^n dvd x" "2^n dvd y"
    and eq: "x+translateN j = y+translateN k"
    and tag: "grade n j = grade n k"
  shows "j=k"
proof -
  have r: "translateN j mod 2^n = translateN k mod 2^n"
    using arg_cong[OF eq, where f="\<lambda>t. t mod (2^n)"]
    by (simp only: residue_of_sum[OF b(1)] residue_of_sum[OF b(2)])
  show ?thesis
  proof (cases "j<n")
    case True
    have kn: "k<n" using tag True by (auto simp: grade_def split: if_splits)
    show ?thesis by (rule translate_inj) (use r in \<open>simp only: mod_less[OF small_translate[OF kn]] mod_less[OF small_translate[OF True]]\<close>)
  next
    case False
    have j: "n\<le>j" using False by simp
    have k: "n\<le>k" using tag False by (auto simp: grade_def split: if_splits)
    show ?thesis
    proof (cases "11*Suc n \<le> j")
      case True
      have h: "11*Suc n \<le> k" using True j k tag by (auto simp: grade_def split: if_splits)
      have sj: "height n \<le> 2^j" by (simp only: height_two, intro power_increasing True) simp
      have sk: "height n \<le> 2^k" by (simp only: height_two, intro power_increasing h) simp
      have a1: "\<not>j<k" using separated_translate[of j k] a eq sj by linarith
      have a2: "\<not>k<j" using separated_translate[of k j] a eq sk by linarith
      then show ?thesis using a1 by simp
    next
      case False
      have div: "j div 2^n = k div 2^n" using tag j k False by (auto simp: grade_def split: if_splits)
      have rem: "j mod 2^n = k mod 2^n" using r
        by (simp only: translateN_def residue_of_sum[OF le_imp_power_dvd[OF j]]
            residue_of_sum[OF le_imp_power_dvd[OF k]])
      have "j = 2^n * (j div 2^n) + j mod 2^n" by (rule mult_div_mod_eq[symmetric])
      also have "\<dots> = 2^n * (k div 2^n) + k mod 2^n" by (simp only: div rem)
      also have "\<dots> = k" by (rule mult_div_mod_eq)
      finally show ?thesis .
    qed
  qed
qed

end
