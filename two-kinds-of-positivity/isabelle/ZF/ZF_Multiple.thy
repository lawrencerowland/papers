theory ZF_Multiple
  imports ZF_Sparse
begin

section \<open>Recovering finite nonempty choices from arbitrarily long rows\<close>

definition seen :: "[i,i] \<Rightarrow> i" where
  "seen(S,j) \<equiv> (\<mu> n. n\<in>nat \<and> j\<in>n \<and> S`n\<noteq>0)"

lemma seen_ok:
  assumes row: "\<exists>n\<in>nat. j\<in>n \<and> S`n\<noteq>0"
  shows "seen(S,j)\<in>nat \<and> j\<in>seen(S,j) \<and> S`seen(S,j)\<noteq>0"
proof -
  obtain n where n: "n\<in>nat" "j\<in>n \<and> S`n\<noteq>0" using row by (rule bexE)
  show ?thesis unfolding seen_def
    by (rule LeastI[where P="\<lambda>i. i\<in>nat \<and> j\<in>i \<and> S`i\<noteq>0", OF conjI[OF n] nat_into_Ord[OF n(1)]])
qed

definition selections :: "(i \<Rightarrow> i) \<Rightarrow> o" where
  "selections(X) \<equiv> \<exists>F\<in>nat -> Pow(\<Union>j\<in>nat. X(j)).
                     \<forall>j\<in>nat. F`j \<subseteq> X(j) \<and> F`j\<noteq>0 \<and> Finite(F`j)"

lemma project_rows:
  assumes sub: "\<And>n. n\<in>nat \<Longrightarrow> S`n\<subseteq>Pi(n,X)" and fin: "\<And>n. n\<in>nat \<Longrightarrow> Finite(S`n)"
    and seen: "\<forall>i\<in>nat. \<exists>n\<in>nat. i\<in>n \<and> S`n\<noteq>0"
  shows "selections(X)"
proof -
  let ?Q = "\<lambda>j. {t`j. t\<in>S`seen(S,j)}"
  have good: "\<And>j. j\<in>nat \<Longrightarrow> ?Q(j) \<subseteq> X(j) \<and> ?Q(j)\<noteq>0 \<and> Finite(?Q(j))"
  proof -
    fix j assume j: "j\<in>nat"
    have n: "seen(S,j)\<in>nat" "j\<in>seen(S,j)" "S`seen(S,j)\<noteq>0" using seen_ok[OF bspec[OF seen j]] by blast+
    have v: "\<And>t. t\<in>S`seen(S,j) \<Longrightarrow> t`j\<in>X(j)"
      by (rule apply_type[OF subsetD[OF sub[OF n(1)]] n(2)])
    have "?Q(j)\<subseteq>X(j)" by (auto intro: v)
    moreover have "?Q(j)\<noteq>0" using n(3) by blast
    moreover have "Finite(?Q(j))" by (rule Finite_RepFun[OF fin[OF n(1)]])
    ultimately show "?Q(j)\<subseteq>X(j) \<and> ?Q(j)\<noteq>0 \<and> Finite(?Q(j))" by blast
  qed
  show ?thesis unfolding selections_def
  proof (rule bexI[where x="\<lambda>j\<in>nat. ?Q(j)"])
    show "\<forall>j\<in>nat. (\<lambda>i\<in>nat. ?Q(i))`j \<subseteq> X(j) \<and> (\<lambda>i\<in>nat. ?Q(i))`j \<noteq> 0 \<and> Finite((\<lambda>i\<in>nat. ?Q(i))`j)"
      using good by simp
    show "(\<lambda>i\<in>nat. ?Q(i))\<in>nat -> Pow(\<Union>j\<in>nat. X(j))"
    proof (rule lam_type)
      fix i assume i: "i\<in>nat"
      show "?Q(i)\<in>Pow(\<Union>j\<in>nat. X(j))" using i good[OF i] by blast
    qed
  qed
qed

section \<open>Martin's axiom with a sequence of dense sets\<close>

theorem ma_failure_implies_multiple:
  assumes ma: ma_countable
    and nonempty: "\<And>j. j\<in>nat \<Longrightarrow> B(j)\<noteq>0" and fin: "\<And>j. j\<in>nat \<Longrightarrow> Finite(B(j))"
    and fail: "\<not>(\<exists>f. f\<in>Pi(nat,B))" and any: "\<And>j. j\<in>nat \<Longrightarrow> X(j)\<noteq>0"
  shows "selections(X)"
proof -
  have prod: "\<And>n. n\<in>nat \<Longrightarrow> Pi(n,X)\<noteq>0" using level_exists[where B=X, OF any] by blast
  interpret P: label_order B "\<lambda>n. Pi(n,X)" by (unfold_locales, rule nonempty, assumption,
      rule fin, assumption, rule prod, assumption, rule fail)
  obtain S where a: "\<forall>n\<in>nat. S`n \<subseteq> Pi(n,X) \<and> S`n \<lesssim> Pi(n,B) \<and> Finite(S`n)"
    and b: "\<forall>i\<in>nat. \<exists>n\<in>nat. i\<in>n \<and> S`n\<noteq>0" using P.sparse_labels[OF ma] by (elim exE conjE)
  show ?thesis by (rule project_rows[OF _ _ b]) (use a in blast)+
qed

end
