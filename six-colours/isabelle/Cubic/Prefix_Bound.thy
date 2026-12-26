theory Prefix_Bound
  imports Path_Laws
begin

section \<open>A finite maximal inequality\<close>

primrec overrun :: "('s \<Rightarrow> 'l \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> 's \<Rightarrow> 'l list \<Rightarrow> real" where
  "overrun T r d s [] = 0"
| "overrun T r d s (a#w) = max 0 (r s - d + overrun T r d (T s a) w)"

lemma overrun_nn: "0 \<le> overrun T r d s w"
  by (cases w) simp_all

lemma overrun_take: "overrun T r d s (take m w) \<le> overrun T r d s w"
proof (induction w arbitrary: s m)
  case Nil then show ?case by simp
next
  case (Cons a w)
  show ?case by (cases m) (auto intro: order_trans[OF add_left_mono[OF Cons.IH] max.cobounded2])
qed

locale stationary =
  fixes W :: "'s set" and p :: "'s \<Rightarrow> real" and T :: "'s \<Rightarrow> 'l \<Rightarrow> 's" and K :: "'s \<Rightarrow> 'l \<Rightarrow> real"
  assumes p_nn: "\<And>s. s\<in>W \<Longrightarrow> 0 \<le> p s"
      and p_one: "(\<Sum>s\<in>W. p s) = 1"
      and k_nn: "\<And>s a. 0 \<le> K s a"
      and k_one: "\<And>s. (\<Sum>a\<in>UNIV. K s a) = 1"
      and stationary: "\<And>f. (\<Sum>s\<in>W. p s * (\<Sum>a\<in>UNIV. K s a * f (T s a))) = (\<Sum>s\<in>W. p s * f s)"
begin

lemma maximal_estimate:
  assumes r: "\<And>s. 0 \<le> r s"
  shows "(\<Sum>s\<in>W. p s * walkE T K s n (\<lambda>w. if overrun T r d s w > 0 then d else 0)) \<le>
      (\<Sum>s\<in>W. p s * r s)"
proof (cases n)
  case 0
  show ?thesis unfolding 0 by (simp add: sum_nonneg p_nn mult_nonneg_nonneg r)
next
  case (Suc m)
  let ?M = "overrun T r d"
  let ?A = "\<lambda>s. walkE T K s m (?M s)"
  let ?B = "\<lambda>s. walkE T K s n (\<lambda>w. if ?M s w > 0 then d else 0)"
  have point: "(if ?M s (a#w) > 0 then d else 0) + ?M s (take m (a#w)) \<le>
        r s + ?M (T s a) w" for s a w
  proof -
    have "0 \<le> r s + ?M (T s a) w" using r overrun_nn by (rule add_nonneg_nonneg)
    then have "(if ?M s (a#w)>0 then d else 0) + ?M s (a#w) \<le> r s + ?M (T s a) w"
      by (auto simp: max_def)
    then show ?thesis by (rule order_trans[OF add_left_mono[OF overrun_take]])
  qed
  have step: "?B s + ?A s \<le> r s + (\<Sum>a\<in>UNIV. K s a * ?A (T s a))" for s
  proof -
    have a: "?A s = walkE T K s n (\<lambda>w. ?M s (take m w))"
      by (rule walkE_prefix[OF k_one, symmetric]) (simp add: Suc)
    have "?B s + ?A s = (\<Sum>a\<in>UNIV. K s a * walkE T K (T s a) m
        (\<lambda>w. (if ?M s (a#w)>0 then d else 0) + ?M s (take m (a#w))))"
      by (subst a, subst walkE_plus[symmetric], subst Suc, rule walkE_Suc)
    also have "\<dots> \<le> (\<Sum>a\<in>UNIV. K s a * walkE T K (T s a) m (\<lambda>w. r s + ?M (T s a) w))"
      by (intro sum_mono mult_left_mono k_nn walkE_mono point)
    also have "\<dots> = r s + (\<Sum>a\<in>UNIV. K s a * ?A (T s a))"
      by (simp only: walkE_plus walkE_const[OF k_one] distrib_left sum.distrib)
         (simp only: sum_distrib_right[symmetric] k_one mult_1_left)
    finally show ?thesis .
  qed
  have "(\<Sum>s\<in>W. p s * (?B s + ?A s)) \<le> (\<Sum>s\<in>W. p s * (r s + (\<Sum>a\<in>UNIV. K s a * ?A (T s a))))"
    by (intro sum_mono mult_left_mono step p_nn)
  then show ?thesis by (simp only: distrib_left sum.distrib stationary[of ?A] add_le_cancel_right)
qed

end

end
