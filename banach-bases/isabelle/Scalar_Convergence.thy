theory Scalar_Convergence
 imports Scalar_Suprema
begin

section \<open>On a tail of the natural numbers\<close>

definition late :: "(i\<Rightarrow>o)\<Rightarrow>o" where
  "late(P) \<equiv> \<exists>N\<in>nat. \<forall>n\<in>nat. N\<le>n \<longrightarrow> P(n)"

lemma late_rule:
  assumes m: "m\<in>nat" and p: "\<And>n. \<lbrakk>n\<in>nat; m\<le>n\<rbrakk> \<Longrightarrow> P(n)"
  shows "late(P)" unfolding late_def by (rule bexI[where x=m], intro ballI impI, rule p, assumption+, rule m)

lemma late_after: "m\<in>nat \<Longrightarrow> late(\<lambda>n. m\<le>n)" by (rule late_rule, assumption+)
lemma late_every: "(\<And>n. n\<in>nat \<Longrightarrow> P(n)) \<Longrightarrow> late(P)" by (rule late_rule[OF nat_0I], assumption+)
lemma late_some:
  assumes p: "late(P)"
  obtains n where "n\<in>nat" and "P(n)"
proof -
  obtain N where m: "N\<in>nat" and a: "\<forall>n\<in>nat. N\<le>n \<longrightarrow> P(n)" using p unfolding late_def by blast
  show thesis by (rule that[OF m mp[OF bspec[OF a m] le_refl[OF nat_into_Ord[OF m]]]])
qed

lemma late_mp:
  assumes p: "late(P)" and imp: "\<And>n. \<lbrakk>n\<in>nat; P(n)\<rbrakk> \<Longrightarrow> Q(n)"
  shows "late(Q)" using p imp unfolding late_def by (blast 8)

lemma late_two:
  assumes p: "late(P)" and q: "late(Q)" and step: "\<And>n. \<lbrakk>n\<in>nat; P(n); Q(n)\<rbrakk> \<Longrightarrow> R(n)"
  shows "late(R)"
proof -
  obtain i where i: "i\<in>nat" and x: "\<forall>n\<in>nat. i\<le>n \<longrightarrow> P(n)" using p unfolding late_def by blast
  obtain j where j: "j\<in>nat" and y: "\<forall>n\<in>nat. j\<le>n \<longrightarrow> Q(n)" using q unfolding late_def by blast
  have k: "j\<le>i #+ j" by (subst add_commute, rule add_le_self[OF j])
  show ?thesis
  proof (rule late_rule[where m="i #+ j", OF add_type])
    fix n assume n: "n\<in>nat" and h: "i #+ j\<le>n"
    show "R(n)" by (rule step[OF n mp[OF bspec[OF x n] le_trans[OF add_le_self[OF i] h]]
        mp[OF bspec[OF y n] le_trans[OF k h]]])
  qed
qed

lemma late_both: "\<lbrakk>late(P); late(Q)\<rbrakk> \<Longrightarrow> late(\<lambda>n. P(n) \<and> Q(n))" by (rule late_two, assumption+, rule conjI, assumption+)

context ordered_coefficients
begin

definition tendsK :: "[i\<Rightarrow>i,i]\<Rightarrow>o" where
  "tendsK(F,x) \<equiv> x\<in>K \<and> (\<forall>n\<in>nat. F(n)\<in>K) \<and> (\<forall>\<epsilon>\<in>K. z0<\<^sub>k\<epsilon> \<longrightarrow> late(\<lambda>n. mag(F(n)-\<^sub>kx)\<le>\<^sub>k\<epsilon>))"

definition cauchyK :: "(i\<Rightarrow>i)\<Rightarrow>o" where
  "cauchyK(F) \<equiv> (\<forall>n\<in>nat. F(n)\<in>K) \<and>
    (\<forall>\<epsilon>\<in>K. z0<\<^sub>k\<epsilon> \<longrightarrow> (\<exists>N\<in>nat. \<forall>i\<in>nat. \<forall>j\<in>nat. N\<le>i \<longrightarrow> N\<le>j \<longrightarrow> mag(F(i)-\<^sub>kF(j))\<le>\<^sub>k\<epsilon>))"

lemma tends_value: "tendsK(F,x) \<Longrightarrow> x\<in>K" unfolding tendsK_def by blast
lemma tends_term: "\<lbrakk>tendsK(F,x); n\<in>nat\<rbrakk> \<Longrightarrow> F(n)\<in>K" unfolding tendsK_def by blast
lemma tends_close:
  "\<lbrakk>tendsK(F,x); z0<\<^sub>k\<epsilon>\<rbrakk> \<Longrightarrow> late(\<lambda>n. mag(F(n)-\<^sub>kx)\<le>\<^sub>k\<epsilon>)" unfolding tendsK_def by (blast dest: ktr)
lemma tends_intro:
  assumes x: "x\<in>K" and f: "\<And>n. n\<in>nat \<Longrightarrow> F(n)\<in>K" and h: "\<And>\<epsilon>. z0<\<^sub>k\<epsilon> \<Longrightarrow> late(\<lambda>n. mag(F(n)-\<^sub>kx)\<le>\<^sub>k\<epsilon>)"
  shows "tendsK(F,x)" unfolding tendsK_def by (intro conjI ballI impI, rule x, rule f, assumption, rule h, assumption)

lemma cauchy_term: "\<lbrakk>cauchyK(F); n\<in>nat\<rbrakk> \<Longrightarrow> F(n)\<in>K" unfolding cauchyK_def by blast
lemma cauchy_at:
  "\<lbrakk>cauchyK(F); z0<\<^sub>k\<epsilon>\<rbrakk> \<Longrightarrow> \<exists>N\<in>nat. \<forall>i\<in>nat. \<forall>j\<in>nat. N\<le>i \<longrightarrow> N\<le>j \<longrightarrow> mag(F(i)-\<^sub>kF(j))\<le>\<^sub>k\<epsilon>"
  unfolding cauchyK_def by (blast dest: ktr)
lemma cauchy_intro:
  assumes f: "\<And>n. n\<in>nat \<Longrightarrow> F(n)\<in>K"
    and e: "\<And>\<epsilon>. z0<\<^sub>k\<epsilon> \<Longrightarrow> \<exists>N\<in>nat. \<forall>i\<in>nat. \<forall>j\<in>nat. N\<le>i \<longrightarrow> N\<le>j \<longrightarrow> mag(F(i)-\<^sub>kF(j))\<le>\<^sub>k\<epsilon>"
  shows "cauchyK(F)" unfolding cauchyK_def by (intro conjI ballI impI, rule f, assumption, rule e, assumption)

end

end
