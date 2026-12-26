theory Reflection
  imports Synchronous_Paths
begin

section \<open>Reflecting rejected instructions into the holding label\<close>

locale sample =
  fixes W :: "'s set" and p :: "'s \<Rightarrow> real"
  assumes W_fin: "finite W"
    and pos: "\<And>s. 0 \<le> p s"
    and outside: "\<And>s. s\<notin>W \<Longrightarrow> p s = 0"
    and mass: "(\<Sum>s\<in>W. p s) = 1"
begin

lemma sum_extend:
  assumes "W\<subseteq>U" "finite U"
  shows "(\<Sum>s\<in>W. p s * f s) = (\<Sum>s\<in>U. p s * f s)"
  by (rule sum.mono_neutral_left[OF assms(2,1)]) (simp add: outside)

lemma bound_extend:
  assumes "finite U" "\<And>s. 0\<le>f s"
  shows "(\<Sum>s\<in>U. p s * f s) \<le> (\<Sum>s\<in>W. p s * f s)"
proof -
  have "(\<Sum>s\<in>U. p s * f s) \<le> (\<Sum>s\<in>W\<union>U. p s * f s)"
    by (rule sum_mono2) (auto intro: W_fin assms pos mult_nonneg_nonneg)
  also have "\<dots> = (\<Sum>s\<in>W. p s * f s)"
    by (rule sum_extend[symmetric]) (simp_all add: W_fin assms)
  finally show ?thesis .
qed

end

locale instructions =
  fixes T :: "'s \<Rightarrow> 'l::finite \<Rightarrow> 's" and q :: "'l \<Rightarrow> real" and rv :: "'l \<Rightarrow> 'l" and hold :: 'l
  assumes undo: "\<And>s a. T (T s a) (rv a) = s"
    and invol: "\<And>a. rv (rv a) = a"
    and qsym: "\<And>a. q (rv a) = q a"
    and rest: "\<And>s. T s hold = s"
    and self: "rv hold = hold"
    and lazy: "1/2 \<le> q hold"
    and q_nn: "\<And>a. 0 \<le> q a"
    and q_one: "(\<Sum>a\<in>UNIV. q a) = 1"
begin

lemma bij_rv: "bij rv"
  by (rule bij_betw_byWitness[where f'=rv]) (simp_all add: invol)

lemma reidx: "inj (\<lambda>s. T s a)"
  by (rule injI) (metis undo)

lemma bij_step: "bij (\<lambda>s. T s a)"
  by (rule bij_betw_byWitness[where f'="\<lambda>s. T s (rv a)"])
     (auto, metis undo, metis invol undo)

end

locale reflecting = sample W p + instructions T q rv hold
  for W :: "'s set" and p and T :: "'s \<Rightarrow> 'l::finite \<Rightarrow> 's" and q rv hold
begin

definition accepted where
  "accepted s a = (if p s = 0 then q a else q a * min 1 (p (T s a) / p s))"

definition reject where
  "reject s = (\<Sum>a\<in>UNIV. q a - accepted s a)"

definition kernel where
  "kernel s a = accepted s a + (if a = hold then reject s else 0)"

lemma ac_bound: "0 \<le> accepted s a" "accepted s a \<le> q a"
proof -
  show "0 \<le> accepted s a"
    by (cases "p s=0", simp add: accepted_def q_nn)
         (simp only: accepted_def if_False, intro mult_nonneg_nonneg q_nn, auto simp: min_def intro: pos divide_nonneg_nonneg)
  have "q a * min 1 (p (T s a) / p s) \<le> q a * 1"
    by (intro mult_left_mono min.cobounded1 q_nn)
  then show "accepted s a \<le> q a" by (simp add: accepted_def)
qed

lemma ac_weight:
  "p s * accepted s a = q a * min (p s) (p (T s a))"
proof (cases "p s=0")
  case True then show ?thesis by (simp add: pos)
next
  case False
  have "0<p s" using pos[of s] False by simp
  then show ?thesis by (auto simp: accepted_def min_def divide_le_eq le_divide_eq
      less_divide_eq divide_less_eq field_simps)
qed

lemma reject_nn: "0 \<le> reject s"
  unfolding reject_def by (intro sum_nonneg diff_ge_0_iff_ge[THEN iffD2] ac_bound)

lemma kernel_nn: "0 \<le> kernel s a"
  unfolding kernel_def by (intro add_nonneg_nonneg ac_bound) (simp add: reject_nn)

lemma kernel_one: "(\<Sum>a\<in>UNIV. kernel s a) = 1"
  by (simp add: kernel_def reject_def sum.distrib sum_subtractf q_one)

lemma balance: "p s * kernel s a = p (T s a) * kernel (T s a) (rv a)"
proof -
  have i: "rv a = hold \<longleftrightarrow> a=hold" by (metis invol self)
  show ?thesis
    by (cases "a=hold") (simp_all add: kernel_def distrib_left ac_weight self rest i qsym undo min.commute)
qed

end

end
