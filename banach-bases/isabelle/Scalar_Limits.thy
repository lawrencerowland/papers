theory Scalar_Limits
 imports Scalar_Convergence
begin

context real_field
begin

section \<open>The supremum of all eventual lower bounds\<close>

definition lower_tail :: "(i\<Rightarrow>i)\<Rightarrow>i" where
  "lower_tail(F) \<equiv> {x\<in>K. late(\<lambda>n. x\<le>\<^sub>kF(n))}"

definition limK :: "(i\<Rightarrow>i)\<Rightarrow>i" where
  "limK(F) \<equiv> supK(lower_tail(F))"

lemma lower_tail_box:
  assumes c: "cauchyK(F)" and e: "z0<\<^sub>k\<epsilon>" and i: "i\<in>nat" and p: "late(\<lambda>n. mag(F(i)-\<^sub>kF(n))\<le>\<^sub>k\<epsilon>)"
  shows "F(i)-\<^sub>k\<epsilon>\<in>lower_tail(F)" "upperK(lower_tail(F),F(i)+\<^sub>k\<epsilon>)"
proof -
  note a=cauchy_term[OF c i] and b=ktr[OF e]
  show "F(i)-\<^sub>k\<epsilon>\<in>lower_tail(F)" unfolding lower_tail_def
    by (rule CollectI, rule ksub[OF a b], rule late_mp[OF p], rule mag_left[OF a cauchy_term[OF c]], assumption+)
  show "upperK(lower_tail(F),F(i)+\<^sub>k\<epsilon>)"
  proof (rule upper_intro[OF kadd[OF a b]])
    fix x assume x: "x\<in>lower_tail(F)"
    have u: "late(\<lambda>n. x\<le>\<^sub>kF(n))" using x unfolding lower_tail_def by blast
    obtain n where n: "n\<in>nat" and h: "x\<le>\<^sub>kF(n) \<and> mag(F(i)-\<^sub>kF(n))\<le>\<^sub>k\<epsilon>" by (rule late_some[OF late_both[OF u p]], rule that, assumption+)
    have v: "mag(F(n)-\<^sub>kF(i))\<le>\<^sub>k\<epsilon>" by (subst mag_sym[OF cauchy_term[OF c n] a], rule conjunct2[OF h])
    show "x\<le>\<^sub>kF(i)+\<^sub>k\<epsilon>" by (rule kr_trans[OF conjunct1[OF h] mag_approx[OF cauchy_term[OF c n] a v]])
  qed
qed

lemma cauchy_late:
  assumes c: "cauchyK(F)" and e: "z0<\<^sub>k\<epsilon>"
  shows "late(\<lambda>i. late(\<lambda>n. mag(F(i)-\<^sub>kF(n))\<le>\<^sub>k\<epsilon>))"
proof -
  obtain N where N: "N\<in>nat" and t: "\<forall>i\<in>nat. \<forall>j\<in>nat. N\<le>i \<longrightarrow> N\<le>j \<longrightarrow> mag(F(i)-\<^sub>kF(j))\<le>\<^sub>k\<epsilon>"
    using cauchy_at[OF c e] by blast
  show ?thesis by (rule late_rule[OF N], rule late_rule[OF N], use t in blast)
qed

lemma lower_bounded:
  assumes c: "cauchyK(F)"
  shows "boundedK(lower_tail(F))"
proof -
  obtain i where i: "i\<in>nat" and p: "late(\<lambda>n. mag(F(i)-\<^sub>kF(n))\<le>\<^sub>ku1)" by (rule late_some[OF cauchy_late[OF c kt_one]], rule that, assumption+)
  show ?thesis by (rule bounded_intro[OF lower_tail_box(1)[OF c kt_one i p] lower_tail_box(2)[OF c kt_one i p]])
qed

lemma limit_value: "cauchyK(F) \<Longrightarrow> limK(F)\<in>K" unfolding limK_def by (rule sup_in[OF lower_bounded], assumption)

theorem cauchy_converges:
  assumes c: "cauchyK(F)"
  shows "tendsK(F,limK(F))"
proof (rule tends_intro[OF limit_value[OF c] cauchy_term[OF c]])
  fix \<epsilon> assume e: "z0<\<^sub>k\<epsilon>"
  show "late(\<lambda>n. mag(F(n)-\<^sub>klimK(F))\<le>\<^sub>k\<epsilon>)"
  proof (rule late_mp[OF cauchy_late[OF c e]])
    fix i assume i: "i\<in>nat" and p: "late(\<lambda>n. mag(F(i)-\<^sub>kF(n))\<le>\<^sub>k\<epsilon>)"
    note s=lower_bounded[OF c] and h=lower_tail_box[OF c e i p]
    show "mag(F(i)-\<^sub>klimK(F))\<le>\<^sub>k\<epsilon>"
      unfolding limK_def by (rule mag_box[OF cauchy_term[OF c i] sup_in[OF s] ktr[OF e]
           sup_bounds[OF s h(1)] sup_least[OF s h(2)]])
  qed
qed


end

end
