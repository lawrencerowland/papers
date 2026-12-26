theory Scalar_Suprema
 imports Magnitude
begin

context ordered_coefficients
begin
section \<open>Dedekind completeness\<close>

definition upperK :: "[i,i]\<Rightarrow>o" where
  "upperK(S,a) \<equiv> a\<in>K \<and> (\<forall>x\<in>S. x\<le>\<^sub>ka)"

definition least_upper :: "[i,i]\<Rightarrow>o" where
  "least_upper(S,a) \<equiv> upperK(S,a) \<and> (\<forall>b\<in>K. upperK(S,b) \<longrightarrow> a\<le>\<^sub>kb)"

definition boundedK :: "i\<Rightarrow>o" where
  "boundedK(S) \<equiv> S\<noteq>0 \<and> (\<exists>a. upperK(S,a))"

definition supK :: "i\<Rightarrow>i" where
  "supK(S) \<equiv> THE x. least_upper(S,x)"

lemma upper_mem: "upperK(S,a) \<Longrightarrow> a\<in>K" unfolding upperK_def by blast
lemma upper_out: "\<lbrakk>upperK(S,a); x\<in>S\<rbrakk> \<Longrightarrow> x\<le>\<^sub>ka" unfolding upperK_def by blast
lemma upper_intro: "\<lbrakk>a\<in>K; \<And>x. x\<in>S \<Longrightarrow> x\<le>\<^sub>ka\<rbrakk> \<Longrightarrow> upperK(S,a)" unfolding upperK_def by blast
lemma ub_least: "\<lbrakk>least_upper(S,x); upperK(S,y)\<rbrakk> \<Longrightarrow> x\<le>\<^sub>ky"
  unfolding least_upper_def upperK_def by blast
lemma ub_upper: "least_upper(S,x) \<Longrightarrow> upperK(S,x)" unfolding least_upper_def by blast
lemma ub_unique: "\<lbrakk>least_upper(S,x); least_upper(S,y)\<rbrakk> \<Longrightarrow> x=y" by (blast intro: kr_anti ub_least ub_upper)
lemma bounded_intro: "\<lbrakk>a\<in>S; upperK(S,b)\<rbrakk> \<Longrightarrow> boundedK(S)" unfolding boundedK_def by blast
lemma bounded_subset: "boundedK(S) \<Longrightarrow> S\<subseteq>K" unfolding boundedK_def upperK_def by (blast dest: kl)
lemma bounded_member: "\<lbrakk>boundedK(S); x\<in>S\<rbrakk> \<Longrightarrow> x\<in>K" by (rule subsetD[OF bounded_subset], assumption+)

end

locale real_field = ordered_coefficients +
  assumes dedekind: "boundedK(S) \<Longrightarrow> \<exists>a. least_upper(S,a)"
begin

lemma sup_law:
  assumes s: "boundedK(S)"
  shows "least_upper(S,supK(S))"
  unfolding supK_def by (rule theI, rule ex_ex1I, rule dedekind[OF s], rule ub_unique, assumption+)

lemmas sup_upper=ub_upper[OF sup_law]
lemmas sup_least=ub_least[OF sup_law]
lemmas sup_in=upper_mem[OF sup_upper]
lemmas sup_bounds=upper_out[OF sup_upper]

lemma sup_le:
  assumes s: "boundedK(S)" and a: "a\<in>K" and h: "\<And>x. x\<in>S \<Longrightarrow> x\<le>\<^sub>ka"
  shows "supK(S)\<le>\<^sub>ka"
  by (rule sup_least[OF s upper_intro[OF a h]])

lemma sup_exceeds:
  assumes s: "boundedK(S)" and h: "a<\<^sub>ksupK(S)"
  shows "\<exists>x\<in>S. a<\<^sub>kx"
proof (rule ccontr)
  assume n: "\<not>(\<exists>x\<in>S. a<\<^sub>kx)"
  have t: "\<And>x. x\<in>S \<Longrightarrow> x\<le>\<^sub>ka" by (rule kr_not[OF ktl[OF h] bounded_member[OF s]], assumption, use n in blast)
  show False by (rule notE[OF kt_noteq[OF h] sup_le[OF s ktl[OF h] t]])
qed


end

end
