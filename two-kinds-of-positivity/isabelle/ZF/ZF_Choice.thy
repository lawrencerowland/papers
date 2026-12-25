theory ZF_Choice
  imports ZF_Width
begin

section \<open>Thinning all the rows at once\<close>

definition narrowed :: "[i,i,i] \<Rightarrow> i" where
  "narrowed(S,j,x) \<equiv> (\<lambda>n\<in>nat. {t\<in>S`n. j\<in>n \<and> t`j=x})"

lemma narrow_at:
  assumes n: "n\<in>nat"
  shows "narrowed(S,j,x)`n = {t\<in>S`n. j\<in>n \<and> t`j=x}"
  by (simp add: n narrowed_def)

lemma recurring_coordinate:
  assumes fin: "Finite(X(j))" and idx: "j\<in>nat" and occ: "long_rows(S)"
    and rows: "\<And>n. n\<in>nat \<Longrightarrow> S`n \<subseteq> Pi(n,X)"
  shows "\<exists>x\<in>X(j). long_rows(narrowed(S,j,x))"
proof -
  let ?P = "\<lambda>x n. narrowed(S,j,x)`n \<noteq> 0"
  have all: "\<forall>b\<in>nat. \<exists>x\<in>X(j). \<exists>n\<in>nat. b\<subseteq>n \<and> ?P(x,n)"
  proof (rule ballI)
    fix b assume b: "b\<in>nat"
    have h: "b \<union> succ(j) \<in> nat" by (rule Un_nat_type[OF b nat_succI[OF idx]])
    obtain n where n: "n\<in>nat" and good: "b \<union> succ(j) \<subseteq> n \<and> S`n \<noteq> 0"
      using bspec[OF occ[unfolded long_rows_def] h] by (rule bexE)
    have j: "j\<in>n" and le: "b\<subseteq>n" using good by blast+
    obtain t where t: "t\<in>S`n" using good by blast
    have val: "t`j\<in>X(j)" by (rule apply_type[OF subsetD[OF rows[OF n] t] j])
    have "t\<in>narrowed(S,j,t`j)`n" by (subst narrow_at[OF n]) (use t j in auto)
    then have nz: "narrowed(S,j,t`j)`n \<noteq> 0" by blast
    show "\<exists>x\<in>X(j). \<exists>n\<in>nat. b\<subseteq>n \<and> ?P(x,n)"
      by (rule bexI[OF _ val], rule bexI[OF _ n], rule conjI[OF le nz])
  qed
  show ?thesis unfolding long_rows_def by (rule recurring_value[where P="?P", OF fin all])
qed

lemma narrower:
  assumes bnd: "S`n \<lesssim> succ(k)" and n: "n\<in>nat" and bad: "\<not>isolates(S,j,n)"
  shows "narrowed(S,j,x)`n \<lesssim> k"
proof (cases "narrowed(S,j,x)`n = 0")
  case True then show ?thesis by (simp add: empty_lepollI)
next
  case False
  let ?F = "{t\<in>S`n. j\<in>n \<and> t`j=x}"
  have sub: "?F \<subseteq> S`n" by blast
  have nz: "?F \<noteq> 0" using False by (simp add: narrow_at[OF n])
  have j: "j\<in>n" and ne: "S`n \<noteq> 0" using nz by blast+
  have "\<exists>t\<in>S`n. t\<notin>?F"
  proof (rule ccontr)
    assume no: "\<not>(\<exists>t\<in>S`n. t\<notin>?F)"
    have same: "\<And>t. t\<in>S`n \<Longrightarrow> t`j=x" using no by blast
    have "isolates(S,j,n)" unfolding isolates_def
      by (intro conjI j ne ballI, rule trans, rule same, assumption, rule sym, rule same, assumption)
    with bad show False by contradiction
  qed
  then obtain t where t: "t\<in>S`n" "t\<notin>?F" by (rule bexE)
  have "?F \<subseteq> S`n - {t}" using sub t(2) by blast
  then show ?thesis by (subst narrow_at[OF n]) (rule lepoll_trans[OF subset_imp_lepoll Diff_sing_lepoll[OF t(1) bnd]], assumption)
qed

section \<open>Bounded width implies a full choice, in ZF alone\<close>

theorem bounded_width_choice:
  assumes factors: "\<And>j. j\<in>nat \<Longrightarrow> Finite(X(j))"
    and k: "k\<in>nat" and occ: "long_rows(S)"
    and rows: "\<And>n. n\<in>nat \<Longrightarrow> S`n \<subseteq> Pi(n,X)"
    and width: "\<And>n. n\<in>nat \<Longrightarrow> S`n \<lesssim> k"
  shows "\<exists>f. f\<in>Pi(nat,X)"
  using k occ rows width
proof (induct arbitrary: S rule: nat_induct)
  case 0
  obtain n where n: "n\<in>nat" and ne: "0\<subseteq>n \<and> S`n \<noteq> 0"
    using bspec[OF "0.prems"(1)[unfolded long_rows_def] nat_0I] by (rule bexE)
  have "S`n = 0" by (rule lepoll_0_is_0[OF "0.prems"(3)[OF n]])
  with ne show ?case by blast
next
  case (succ k)
  show ?case
  proof (cases "\<forall>j\<in>nat. \<exists>n\<in>nat. isolates(S,j,n)")
    case True
    let ?f = "\<lambda>j\<in>nat. \<Union>u\<in>S`first_row(S,j). u`j"
    have "?f \<in> Pi(nat,X)"
    proof (rule lam_type)
      fix j assume j: "j\<in>nat"
      show "(\<Union>u\<in>S`first_row(S,j). u`j)\<in>X(j)"
        by (rule isolated_entry[OF _ bspec[OF True j]], rule succ.prems(2), assumption)
    qed
    then show ?thesis by (rule exI)
  next
    case False
    obtain j where j: "j\<in>nat" "\<forall>n\<in>nat. \<not>isolates(S,j,n)" using False by blast
    have "\<exists>x\<in>X(j). long_rows(narrowed(S,j,x))"
      by (rule recurring_coordinate[where X=X, OF factors[OF j(1)] j(1) succ.prems(1)])
         (rule succ.prems(2), assumption)
    then obtain x where x: "x\<in>X(j)" and occ: "long_rows(narrowed(S,j,x))" by (rule bexE)
    show ?thesis
    proof (rule succ.hyps(2)[OF occ])
      fix n assume n: "n\<in>nat"
      show "narrowed(S,j,x)`n \<subseteq> Pi(n,X)"
        by (subst narrow_at[OF n]) (rule subset_trans[OF _ succ.prems(2)[OF n]], blast)
    next
      fix n assume n: "n\<in>nat"
      show "narrowed(S,j,x)`n \<lesssim> k"
        by (rule narrower[OF succ.prems(3)[OF n] n bspec[OF j(2) n]])
    qed
  qed
qed

end
