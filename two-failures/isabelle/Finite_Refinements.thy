section \<open>Finite choice for a finite set of requests\<close>
theory Finite_Refinements imports Covers
begin

lemma finite_representatives:
  assumes f: "Finite(A)" and r: "\<forall>a\<in>A. \<exists>b\<in>B. R(a,b)"
  shows "\<exists>F\<in>Fin(B). \<forall>a\<in>A. \<exists>b\<in>F. R(a,b)"
proof -
  have "Finite(A) \<Longrightarrow> (\<forall>a\<in>A. \<exists>b\<in>B. R(a,b)) \<longrightarrow>
      (\<exists>F\<in>Fin(B). \<forall>a\<in>A. \<exists>b\<in>F. R(a,b))"
  proof -
    assume t: "Finite(A)"
    show "(\<forall>a\<in>A. \<exists>b\<in>B. R(a,b)) \<longrightarrow> (\<exists>F\<in>Fin(B). \<forall>a\<in>A. \<exists>b\<in>F. R(a,b))"
    using t
    proof (induct rule: Finite_induct)
      case 0 show ?case by (rule impI, rule bexI[where x=0], simp_all)
    next
      case (cons a S)
      show ?case
      proof
        assume h: "\<forall>x\<in>cons(a,S). \<exists>b\<in>B. R(x,b)"
        obtain b where b: "b\<in>B" "R(a,b)" using h by auto
        have s: "\<forall>x\<in>S. \<exists>b\<in>B. R(x,b)" using h by auto
        obtain F where y: "F\<in>Fin(B)" "\<forall>x\<in>S. \<exists>b\<in>F. R(x,b)" using mp[OF cons.hyps(3) s] by blast
        show "\<exists>F\<in>Fin(B). \<forall>x\<in>cons(a,S). \<exists>b\<in>F. R(x,b)"
          by (rule bexI[OF _ Fin.consI[OF b(1) y(1)]], use b(2) y(2) in auto)
      qed
    qed
  qed
  then show ?thesis using f r by blast
qed

end
