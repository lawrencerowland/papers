theory Descending_Repair
  imports ZF
begin

section \<open>Descent on ranks in pure ZF\<close>

lemma rank_induct_set:
  fixes k :: "i \<Rightarrow> i" and P :: "i \<Rightarrow> o"
  assumes x: "x\<in>V"
    and step: "\<And>a. \<lbrakk>a\<in>V; \<And>b. \<lbrakk>b\<in>V; k(b)\<in>k(a)\<rbrakk> \<Longrightarrow> P(b)\<rbrakk> \<Longrightarrow> P(a)"
  shows "P(x)"
proof -
  have transfer: "\<And>r. \<forall>a\<in>V. k(a)=r \<longrightarrow> P(a)"
  proof -
    fix r
    show "\<forall>a\<in>V. k(a)=r \<longrightarrow> P(a)"
    proof (induct r rule: eps_induct)
      fix r
      assume ih: "\<forall>s\<in>r. \<forall>a\<in>V. k(a)=s \<longrightarrow> P(a)"
      show "\<forall>a\<in>V. k(a)=r \<longrightarrow> P(a)"
        by (intro ballI impI, rule step) (use ih in blast)+
    qed
  qed
  from bspec[OF transfer[of "k(x)"] x] show ?thesis by simp
qed

end
