theory ZF_Width
  imports ZF
begin

section \<open>One coordinate and finitely many possible values\<close>

lemma bounded_union:
  assumes fin: "Finite(A)"
    and bounded: "\<forall>x\<in>A. \<exists>b\<in>nat. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>P(x,n)"
  shows "\<exists>b\<in>nat. \<forall>x\<in>A. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>P(x,n)"
  using fin bounded
proof (induct rule: Finite_induct)
  case 0 then show ?case by (rule_tac x=0 in bexI, auto)
next
  case (cons x B)
  obtain a where a: "a\<in>nat" "\<forall>n\<in>nat. a\<subseteq>n \<longrightarrow> \<not>P(x,n)" using bspec[OF cons.prems consI1] by (rule bexE)
  have rest: "\<forall>y\<in>B. \<exists>b\<in>nat. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>P(y,n)"
    by (rule ballI, rule bspec[OF cons.prems], rule consI2, assumption)
  obtain b where b: "b\<in>nat" "\<forall>y\<in>B. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>P(y,n)" using cons.hyps(3)[OF rest] by (rule bexE)
  show ?case by (rule bexI[OF _ Un_nat_type[OF a(1) b(1)]]) (use a b in blast)
qed

lemma recurring_value:
  assumes fin: "Finite(A)"
    and occ: "\<forall>b\<in>nat. \<exists>x\<in>A. \<exists>n\<in>nat. b\<subseteq>n \<and> P(x,n)"
  shows "\<exists>x\<in>A. \<forall>b\<in>nat. \<exists>n\<in>nat. b\<subseteq>n \<and> P(x,n)"
proof (rule ccontr)
  assume no: "\<not>(\<exists>x\<in>A. \<forall>b\<in>nat. \<exists>n\<in>nat. b\<subseteq>n \<and> P(x,n))"
  have all: "\<forall>x\<in>A. \<exists>b\<in>nat. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>P(x,n)" using no unfolding Ball_def Bex_def by fast
  have "\<exists>b\<in>nat. \<forall>x\<in>A. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>P(x,n)" by (rule bounded_union[OF fin all])
  with occ show False unfolding Ball_def Bex_def by fast
qed

section \<open>Recovering a choice when a row isolates each coordinate\<close>

definition long_rows :: "i \<Rightarrow> o" where
  "long_rows(S) \<equiv> \<forall>b\<in>nat. \<exists>n\<in>nat. b\<subseteq>n \<and> S`n \<noteq> 0"

definition isolates :: "[i,i,i] \<Rightarrow> o" where
  "isolates(S,j,n) \<equiv> j\<in>n \<and> S`n \<noteq> 0 \<and> (\<forall>u\<in>S`n. \<forall>v\<in>S`n. u`j=v`j)"

definition first_row :: "[i,i] \<Rightarrow> i" where
  "first_row(S,j) \<equiv> (\<mu> n. n\<in>nat \<and> isolates(S,j,n))"

lemma first_row_ok:
  assumes row: "\<exists>n\<in>nat. isolates(S,j,n)"
  shows "first_row(S,j)\<in>nat \<and> isolates(S,j,first_row(S,j))"
proof -
  obtain n where n: "n\<in>nat" "isolates(S,j,n)" using row by blast
  show ?thesis unfolding first_row_def
    by (rule LeastI[where P="\<lambda>i. i\<in>nat \<and> isolates(S,j,i)", OF conjI[OF n] nat_into_Ord[OF n(1)]])
qed

lemma isolated_entry:
  assumes rows: "\<And>n. n\<in>nat \<Longrightarrow> S`n \<subseteq> Pi(n,X)"
    and j: "\<exists>n\<in>nat. isolates(S,j,n)"
  shows "(\<Union>u\<in>S`first_row(S,j). u`j) \<in> X(j)"
proof -
  let ?n = "first_row(S,j)"
  have n: "?n\<in>nat" "j\<in>?n" "S`?n \<noteq> 0" "\<forall>u\<in>S`?n. \<forall>v\<in>S`?n. u`j=v`j"
    using first_row_ok[OF j] unfolding isolates_def by blast+
  obtain t where t: "t\<in>S`?n" using n(3) by blast
  have val: "t`j \<in> X(j)" by (rule apply_type[OF subsetD[OF rows[OF n(1)] t] n(2)])
  have eq: "\<And>v. v\<in>S`?n \<Longrightarrow> v`j=t`j" using n(4) t by blast
  have "(\<Union>u\<in>S`?n. u`j) = t`j" proof (rule equalityI)
    show "(\<Union>u\<in>S`?n. u`j) \<subseteq> t`j"
    proof (rule UN_least)
      fix u assume u: "u\<in>S`?n"
      show "u`j \<subseteq> t`j" by (subst eq[OF u], rule subset_refl)
    qed
    show "t`j \<subseteq> (\<Union>u\<in>S`?n. u`j)" by (rule UN_upper[OF t])
  qed
  then show ?thesis using val by simp
qed
end
