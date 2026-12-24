section \<open>A single operation for all compatible pairs would suffice\<close>
theory Joining_Records imports Dense_Tree
begin

definition merger :: "[i,[i,i]\<Rightarrow>i]\<Rightarrow>o" where
  "merger(P,B) \<equiv> \<forall>p\<in>P. \<forall>q\<in>P. extends_both(P,p,q) \<longrightarrow>
      B(p,q)\<in>P \<and> p\<subseteq>B(p,q) \<and> q\<subseteq>B(p,q)"

text \<open>A specifically given step which strengthens its input and meets
  the next request yields a directed family by recursion.\<close>

lemma unbounded_range:
  assumes a: "a\<in>P" and v: "\<And>n p. \<lbrakk>n\<in>nat; p\<in>P\<rbrakk> \<Longrightarrow>
     K(n,p)\<in>P \<and> p\<subseteq>K(n,p) \<and> R(n,K(n,p))"
  shows "\<exists>F. directed_in(P,F) \<and> (\<forall>i\<in>nat. \<exists>p\<in>F. R(i,p))"
proof -
  let ?g = "\<lambda>n. nat_rec(n,a,K)"
  let ?F = "{?g(n). n\<in>nat}"
  have t: "\<And>n. n\<in>nat \<Longrightarrow> ?g(n)\<in>P"
  proof -
    fix n assume n: "n\<in>nat" show "?g(n)\<in>P"
    using n
    proof (induct n)
      case 0 show ?case by (simp add: nat_rec_0 a)
    next
      case (succ n)
      show ?case by (simp only: nat_rec_succ[OF succ.hyps(1)], rule conjunct1[OF v[OF succ.hyps]])
    qed
  qed
  have succs: "\<And>n. n\<in>nat \<Longrightarrow> ?g(n)\<subseteq>?g(succ(n)) \<and> R(n,?g(succ(n)))"
  proof -
    fix n assume n: "n\<in>nat"
    show "?g(n)\<subseteq>?g(succ(n)) \<and> R(n,?g(succ(n)))"
      by (simp only: nat_rec_succ[OF n], rule conjunct2[OF v[OF n t[OF n]]])
  qed
  have z: "\<And>j. j\<in>nat \<Longrightarrow> \<forall>i\<in>nat. i\<subseteq>j \<longrightarrow> ?g(i)\<subseteq>?g(j)"
  proof -
    fix j assume j: "j\<in>nat"
    show "\<forall>i\<in>nat. i\<subseteq>j \<longrightarrow> ?g(i)\<subseteq>?g(j)"
    using j
    proof (induct j)
      case 0
      show ?case
      proof (intro ballI impI)
        fix i assume "i\<subseteq>0"
        then have "i=0" by blast
        then show "?g(i)\<subseteq>?g(0)" by simp
      qed
    next
      case (succ j)
      show ?case
      proof (intro ballI impI)
        fix i assume i: "i\<in>nat" and h: "i\<subseteq>succ(j)"
        show "?g(i)\<subseteq>?g(succ(j))"
        proof (cases "i=succ(j)")
          case True then show ?thesis by simp
        next
          case False
          have b: "i\<subseteq>j"
          proof (rule ccontr)
            assume "\<not>i\<subseteq>j"
            then have a: "j\<in>i" using h by blast
            have v: "j\<subseteq>i" using nat_up[OF i succ.hyps(1)] \<open>\<not>i\<subseteq>j\<close> by blast
            have "i=succ(j)" using h v a by blast
            then show False using False by simp
          qed
          show ?thesis by (rule subset_trans[OF mp[OF bspec[OF succ.hyps(2) i] b] conjunct1[OF succs[OF succ.hyps(1)]]])
        qed
      qed
    qed
  qed
  have b: "\<And>n. n\<in>nat \<Longrightarrow> ?g(n)\<in>?F" by (rule RepFunI, assumption)
  have m: "\<forall>p\<in>?F. \<forall>q\<in>?F. \<exists>s\<in>?F. p\<subseteq>s \<and> q\<subseteq>s"
  proof (intro ballI)
    fix p q assume p: "p\<in>?F" and q: "q\<in>?F"
    obtain i where i: "i\<in>nat" "p=?g(i)" using p by blast
    obtain j where j: "j\<in>nat" "q=?g(j)" using q by blast
    show "\<exists>s\<in>?F. p\<subseteq>s \<and> q\<subseteq>s"
    proof (rule disjE[OF nat_up[OF i(1) j(1)]])
      assume h: "i\<subseteq>j"
      show ?thesis by (rule bexI[OF _ b[OF j(1)]], simp only: i(2) j(2), use mp[OF bspec[OF z[OF j(1)] i(1)] h] in auto)
    next
      assume h: "j\<subseteq>i"
      show ?thesis by (rule bexI[OF _ b[OF i(1)]], simp only: i(2) j(2), use mp[OF bspec[OF z[OF i(1)] j(1)] h] in auto)
    qed
  qed
  have p: "?F\<subseteq>P" using t by blast
  have f: "directed_in(P,?F)" using p b[OF nat_0I] m unfolding directed_in_def by blast
  have l: "\<forall>i\<in>nat. \<exists>p\<in>?F. R(i,p)"
  proof (rule ballI)
    fix n assume n: "n\<in>nat"
    show "\<exists>s\<in>?F. R(n,s)" by (rule bexI[OF _ b[OF nat_succI[OF n]]], rule conjunct2[OF succs[OF n]])
  qed
  show ?thesis by (rule exI[where x="?F"], rule conjI[OF f l])
qed

end
