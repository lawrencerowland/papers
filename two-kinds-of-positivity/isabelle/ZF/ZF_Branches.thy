theory ZF_Branches
  imports ZF
begin

section \<open>Finite initial products in ZF\<close>

lemma finite_indexed_union:
  assumes a: "Finite(A)" and b: "\<And>j. j\<in>A \<Longrightarrow> Finite(B(j))"
  shows "Finite(\<Union>j\<in>A. B(j))"
  by (rule Finite_Union[OF _ Finite_RepFun[OF a]]) (auto intro: b)

lemma finite_levels:
  assumes fin: "\<And>j. j\<in>nat \<Longrightarrow> Finite(B(j))" and n: "n\<in>nat"
  shows "Finite(Pi(n,B))"
  using n
proof (induct rule: nat_induct)
  case 0 then show ?case by simp
next
  case (succ n)
  let ?F = "\<Union>x\<in>B(n). {cons(\<langle>n,x\<rangle>,f). f\<in>Pi(n,B)}"
  have small: "Finite(?F)"
    by (rule finite_indexed_union[OF fin[OF succ.hyps(1)]], rule Finite_RepFun[OF succ.hyps(2)])
  have "Pi(succ(n),B) \<subseteq> ?F"
  proof (rule subsetI)
    fix t assume t: "t\<in>Pi(succ(n),B)"
    have val: "t`n\<in>B(n)" by (rule apply_type[OF t], simp)
    have part: "restrict(t,n)\<in>Pi(n,B)" by (rule restrict_type2[OF t]) auto
    have eq: "t=cons(\<langle>n,t`n\<rangle>,restrict(t,n))"
      using fun_cons_restrict_eq[OF range_of_fun[OF t, unfolded succ_def]] .
    show "t\<in>?F"
    proof (rule UN_I[OF val])
      have "cons(\<langle>n,t`n\<rangle>,restrict(t,n))\<in>{cons(\<langle>n,t`n\<rangle>,f). f\<in>Pi(n,B)}"
        by (rule RepFunI[OF part])
      then show "t\<in>{cons(\<langle>n,t`n\<rangle>,f). f\<in>Pi(n,B)}" by (subst (1) eq)
    qed
  qed
  then show ?case by (rule subset_Finite[OF _ small])
qed

lemma level_exists:
  assumes b: "\<And>j. j\<in>nat \<Longrightarrow> B(j) \<noteq> 0" and n: "n\<in>nat"
  shows "\<exists>t. t\<in>Pi(n,B)"
  using n
proof (induct rule: nat_induct)
  case 0 then show ?case by (rule_tac x=0 in exI, simp)
next
  case (succ n)
  obtain t where t: "t\<in>Pi(n,B)" using succ.hyps(2) by (rule exE)
  obtain y where y: "y\<in>B(n)" using b[OF succ.hyps(1)] by blast
  let ?s = "\<lambda>j\<in>succ(n). if j=n then y else t`j"
  show ?case
  proof (rule exI[of _ ?s], rule lam_type)
    fix j assume j: "j\<in>succ(n)"
    show "(if j=n then y else t`j) \<in> B(j)"
      using j y by (cases "j=n") (auto intro: apply_type[OF t])
  qed
qed

lemma extend_branch:
  assumes b: "\<And>j. j\<in>nat \<Longrightarrow> B(j) \<noteq> 0" and n: "n\<in>nat"
    and t: "t\<in>Pi(m,B)" and sub: "m\<subseteq>n"
  shows "\<exists>u\<in>Pi(n,B). t \<subseteq> u"
proof -
  obtain g where g: "g\<in>Pi(n,B)" using level_exists[where B=B, OF b n] by (rule exE)
  let ?u = "\<lambda>j\<in>n. if j\<in>m then t`j else g`j"
  have u: "?u \<in> Pi(n,B)"
  proof (rule lam_type)
    fix j assume j: "j\<in>n"
    show "(if j\<in>m then t`j else g`j)\<in>B(j)" by (cases "j\<in>m") (auto intro: apply_type[OF t] apply_type[OF g j])
  qed
  have "t \<subseteq> ?u"
  proof (rule subsetI)
    fix z assume z: "z\<in>t"
    obtain i v where iv: "i\<in>m" "v\<in>B(i)" "z=\<langle>i,v\<rangle>"
      using subsetD[OF fun_is_rel[OF t] z] by auto
    have j: "i\<in>n" using sub iv(1) by blast
    have tv: "t`i=v" by (rule apply_equality[OF _ t]) (use z iv in auto)
    have "\<langle>i,?u`i\<rangle>\<in>?u" by (rule apply_Pair[OF u j])
    then show "z\<in>?u" by (simp add: j iv tv)
  qed
  then show ?thesis by (rule bexI[OF _ u])
qed

end
