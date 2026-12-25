theory ZF_Two_Steps
  imports ZF
begin

section \<open>The countable fork and the powerset with a strongest condition\<close>

definition preden :: "[i,[i,i]\<Rightarrow>o,i]\<Rightarrow>o" where
  "preden(P,r,D) \<equiv> D\<subseteq>P \<and> (\<forall>p\<in>P. \<exists>q\<in>D. \<exists>s\<in>P. r(s,p) \<and> r(s,q))"

definition third :: "[i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "third(P,r) \<equiv> \<forall>D. preden(P,r,D) \<longrightarrow> (\<exists>E. E\<subseteq>D \<and> E \<lesssim> nat \<and> preden(P,r,E))"

definition ordered_top :: "[i,[i,i]\<Rightarrow>o,i]\<Rightarrow>o" where
  "ordered_top(P,r,t) \<equiv> t\<in>P \<and> (\<forall>x\<in>P. r(x,x) \<and> r(x,t)) \<and>
     (\<forall>x\<in>P. \<forall>y\<in>P. r(x,y) \<longrightarrow> r(y,x) \<longrightarrow> x=y) \<and>
     (\<forall>x\<in>P. \<forall>y\<in>P. \<forall>z\<in>P. r(x,y) \<longrightarrow> r(y,z) \<longrightarrow> r(x,z))"

abbreviation fork :: i where "fork \<equiv> succ(nat)"
abbreviation row :: "[i,i]\<Rightarrow>o" where "row(p,q) \<equiv> p=q \<or> q=nat"
abbreviation labels :: "[i,i]\<Rightarrow>o" where "labels(x,y) \<equiv> x\<subseteq>y"
abbreviation cells :: "i\<Rightarrow>i" where "cells(Y) \<equiv> fork \<times> Pow(Y)"
definition pair_le :: "[i,i]\<Rightarrow>o" where
  "pair_le(p,q) \<equiv> row(fst(p),fst(q)) \<and> snd(p)\<subseteq>snd(q)"

definition choices :: o where
  "choices \<equiv> \<forall>A. (\<forall>n\<in>nat. A`n\<noteq>0) \<longrightarrow> (\<exists>f. f\<in>Pi(nat,\<lambda>n. A`n))"

lemma fork_order: "ordered_top(fork,row,nat)"
  unfolding ordered_top_def by blast

lemma label_order: "ordered_top(Pow(Y),labels,Y)"
  unfolding ordered_top_def by (intro conjI ballI impI subset_refl, auto intro: subset_trans)

lemma fork_size: "fork \<lesssim> nat"
  unfolding succ_def by (rule nat_cons_lepoll, rule lepoll_refl)

lemma fork_third: "third(fork,row)"
proof (unfold third_def, intro allI impI)
  fix D assume d: "preden(fork,row,D)"
  have sub: "D\<subseteq>fork" by (rule conjunct1[OF d[unfolded preden_def]])
  have small: "D \<lesssim> nat" by (rule lepoll_trans[OF subset_imp_lepoll[OF sub] fork_size])
  show "\<exists>E. E\<subseteq>D \<and> E \<lesssim> nat \<and> preden(fork,row,E)"
    by (rule exI[of _ D], intro conjI subset_refl small d)
qed

lemma label_third: "third(Pow(Y),labels)"
proof (unfold third_def, intro allI impI)
  fix D assume d: "preden(Pow(Y),labels,D)"
  have z: "0\<in>Pow(Y)" by simp
  obtain a where a: "a\<in>D" using bspec[OF conjunct2[OF d[unfolded preden_def]] z] by blast
  have small: "{a} \<lesssim> nat"
    unfolding lepoll_def by (rule exI[where x="\<lambda>x\<in>{a}. 0"], rule lam_injective) auto
  have aY: "a\<in>Pow(Y)" by (rule subsetD[OF conjunct1[OF d[unfolded preden_def]] a])
  have base: "preden(Pow(Y),labels,{a})"
    unfolding preden_def using aY by (auto intro: bexI[where x=0])
  show "\<exists>E. E\<subseteq>D \<and> E \<lesssim> nat \<and> preden(Pow(Y),labels,E)"
    by (rule exI[of _ "{a}"], intro conjI small base, use a in auto)
qed

lemma row_test:
  assumes sub: "E\<subseteq>cells(Y)"
  shows "preden(cells(Y),pair_le,E) \<longleftrightarrow> (\<forall>n\<in>nat. \<exists>q\<in>E. row(n,fst(q)))"
proof
  assume d: "preden(cells(Y),pair_le,E)"
  show "\<forall>n\<in>nat. \<exists>q\<in>E. row(n,fst(q))"
  proof
    fix n assume n: "n\<in>nat"
    have t: "\<langle>n,0\<rangle>\<in>cells(Y)" using n by auto
    obtain q s where qs: "q\<in>E" "s\<in>cells(Y)" "pair_le(s,\<langle>n,0\<rangle>)" "pair_le(s,q)"
      using bspec[OF conjunct2[OF d[unfolded preden_def]] t] by blast
    show "\<exists>q\<in>E. row(n,fst(q))"
      by (rule bexI[OF _ qs(1)]) (use qs(3,4) n in \<open>auto simp: pair_le_def dest: mem_irrefl\<close>)
  qed
next
  assume hit: "\<forall>n\<in>nat. \<exists>q\<in>E. row(n,fst(q))"
  show "preden(cells(Y),pair_le,E)"
  proof (unfold preden_def, intro conjI sub ballI)
    fix p assume p: "p\<in>cells(Y)"
    have ip: "fst(p)\<in>fork" using p by auto
    obtain n where n: "n\<in>nat" "row(n,fst(p))"
      using ip by (auto intro: bexI[where x=0])
    obtain q where q: "q\<in>E" "row(n,fst(q))" using bspec[OF hit n(1)] by blast
    show "\<exists>q\<in>E. \<exists>s\<in>cells(Y). pair_le(s,p) \<and> pair_le(s,q)"
      by (rule bexI[OF _ q(1)], rule bexI[where x="\<langle>n,0\<rangle>"]) (use n q in \<open>auto simp: pair_le_def\<close>)
  qed
qed

section \<open>Least codes recover a choice in each row\<close>

definition first_code :: "[i\<Rightarrow>i,i]\<Rightarrow>i" where
  "first_code(c,A) \<equiv> \<mu> n. n\<in>nat \<and> (\<exists>x\<in>A. c(x)=n)"

definition least_decision :: "[i\<Rightarrow>i,i]\<Rightarrow>i" where
  "least_decision(c,A) \<equiv> \<Union>{x\<in>A. c(x)=first_code(c,A)}"

lemma least_decision_in:
  assumes non: "A\<noteq>0" and values: "\<And>x. x\<in>A \<Longrightarrow> c(x)\<in>nat"
    and un: "\<And>x y. x\<in>A \<Longrightarrow> y\<in>A \<Longrightarrow> c(x)=c(y) \<Longrightarrow> x=y"
  shows "least_decision(c,A)\<in>A"
proof -
  obtain a where a: "a\<in>A" using non by blast
  let ?P = "\<lambda>n. n\<in>nat \<and> (\<exists>x\<in>A. c(x)=n)"
  have start: "?P(c(a))" using a values[OF a] by blast
  have "?P(first_code(c,A))" unfolding first_code_def
    by (rule LeastI[where P="?P", OF start nat_into_Ord[OF values[OF a]]])
  then obtain x where x: "x\<in>A" "c(x)=first_code(c,A)" by blast
  have "{y\<in>A. c(y)=first_code(c,A)}={x}"
    by (rule equalityI) (use x in \<open>auto intro: un\<close>)
  then show ?thesis using x(1) unfolding least_decision_def by simp
qed


theorem products_imply_choices:
  assumes product: "\<And>Y. third(cells(Y),pair_le)"
  shows choices
proof (unfold choices_def, intro allI impI)
  fix A assume live: "\<forall>n\<in>nat. A`n\<noteq>0"
  let ?Y = "\<Union>n\<in>nat. A`n"
  let ?D = "\<Union>n\<in>nat. {\<langle>n,{x}\<rangle>. x\<in>A`n}"
  have sub: "?D\<subseteq>cells(?Y)" by auto
  have dense: "preden(cells(?Y),pair_le,?D)"
  proof (rule iffD2[OF row_test[OF sub]], intro ballI)
    fix n assume n: "n\<in>nat"
    obtain x where x: "x\<in>A`n" using bspec[OF live n] by blast
    show "\<exists>q\<in>?D. row(n,fst(q))" by (rule bexI[where x="\<langle>n,{x}\<rangle>"]) (use x n in auto)
  qed
  obtain E where e: "E\<subseteq>?D" "E \<lesssim> nat" "preden(cells(?Y),pair_le,E)"
    using product[of ?Y, unfolded third_def, THEN spec, THEN mp, OF dense] by blast
  obtain c where code: "c\<in>inj(E,nat)" using e(2) unfolding lepoll_def by blast
  let ?H = "\<lambda>n. {x\<in>A`n. \<langle>n,{x}\<rangle>\<in>E}"
  have hit: "\<And>n. n\<in>nat \<Longrightarrow> ?H(n)\<noteq>0"
  proof -
    fix n assume n: "n\<in>nat"
    have test: "\<forall>i\<in>nat. \<exists>q\<in>E. row(i,fst(q))"
      by (rule iffD1[OF row_test[OF subset_trans[OF e(1) sub]] e(3)])
    obtain q where q: "q\<in>E" "row(n,fst(q))" using bspec[OF test n] by blast
    obtain j x where j: "j\<in>nat" "x\<in>A`j" "q=\<langle>j,{x}\<rangle>"
      using subsetD[OF e(1) q(1)] by blast
    have eq: "j=n" using q(2) j(1,3) by (auto dest: mem_irrefl)
    have "x\<in>?H(n)" using eq j(2,3) q(1) by auto
    thus "?H(n)\<noteq>0" by blast
  qed
  let ?code = "\<lambda>n x. c`\<langle>n,{x}\<rangle>"
  show "\<exists>f. f\<in>Pi(nat,\<lambda>n. A`n)"
  proof (rule exI[where x="\<lambda>n\<in>nat. least_decision(?code(n),?H(n))"], rule lam_type)
    fix n assume n: "n\<in>nat"
    have member: "\<And>x. x\<in>?H(n) \<Longrightarrow> \<langle>n,{x}\<rangle>\<in>E" by simp
    have "least_decision(?code(n),?H(n))\<in>?H(n)"
    proof (rule least_decision_in[OF hit[OF n]])
      fix x assume x: "x\<in>?H(n)"
      show "?code(n,x)\<in>nat" by (rule apply_type[OF inj_is_fun[OF code] member[OF x]])
    next
      fix x y assume x: "x\<in>?H(n)" and y: "y\<in>?H(n)" and same: "?code(n,x)=?code(n,y)"
      have "\<langle>n,{x}\<rangle>=\<langle>n,{y}\<rangle>"
        by (rule inj_apply_equality[OF code same member[OF x] member[OF y]])
      thus "x=y" by simp
    qed
    thus "least_decision(?code(n),?H(n))\<in>A`n" by simp
  qed
qed

section \<open>The converse for the full family of products\<close>

lemma counted_image: "{f(n). n\<in>nat} \<lesssim> nat"
proof -
  let ?F = "{f(n). n\<in>nat}"
  let ?m = "\<lambda>x. \<mu> i. i\<in>nat \<and> f(i)=x"
  have ok: "\<And>x. x\<in>?F \<Longrightarrow> ?m(x)\<in>nat \<and> f(?m(x))=x"
  proof -
    fix x assume "x\<in>?F"
    then obtain n where n: "n\<in>nat" "f(n)=x" by blast
    let ?P = "\<lambda>i. i\<in>nat \<and> f(i)=x"
    show "?P(?m(x))" by (rule LeastI[where P="?P", OF conjI[OF n] nat_into_Ord[OF n(1)]])
  qed
  show ?thesis unfolding lepoll_def
    by (rule exI[where x="\<lambda>x\<in>?F. ?m(x)"], rule lam_injective[where d=f])
       (rule ok[THEN conjunct1], assumption, rule ok[THEN conjunct2], assumption)
qed

theorem choices_imply_products:
  assumes ac: choices
  shows "third(cells(Y),pair_le)"
proof (unfold third_def, intro allI impI)
  fix D assume d: "preden(cells(Y),pair_le,D)"
  have sub: "D\<subseteq>cells(Y)" by (rule conjunct1[OF d[unfolded preden_def]])
  have rows: "\<forall>n\<in>nat. \<exists>q\<in>D. row(n,fst(q))" by (rule iffD1[OF row_test[OF sub] d])
  let ?X = "\<lambda>n\<in>nat. {q\<in>D. row(n,fst(q))}"
  have live: "\<forall>n\<in>nat. ?X`n\<noteq>0"
  proof
    fix n assume n: "n\<in>nat"
    obtain q where q: "q\<in>D" "row(n,fst(q))" using bspec[OF rows n] by blast
    have "q\<in>?X`n" using n q by simp
    thus "?X`n\<noteq>0" by blast
  qed
  obtain f where f: "f\<in>Pi(nat,\<lambda>n. ?X`n)" using ac[unfolded choices_def, THEN spec, THEN mp, OF live] by blast
  let ?E = "{f`n. n\<in>nat}"
  have ok: "\<And>n. n\<in>nat \<Longrightarrow> f`n\<in>D \<and> row(n,fst(f`n))"
  proof -
    fix n assume n: "n\<in>nat"
    show "f`n\<in>D \<and> row(n,fst(f`n))" using apply_type[OF f n] n by simp
  qed
  have e: "?E\<subseteq>D" using ok by blast
  have ready: "preden(cells(Y),pair_le,?E)"
  proof (rule iffD2[OF row_test[OF subset_trans[OF e sub]]], intro ballI)
    fix n assume n: "n\<in>nat"
    show "\<exists>q\<in>?E. row(n,fst(q))"
      by (rule bexI[where x="f`n"], rule conjunct2[OF ok[OF n]]) (use n in auto)
  qed
  show "\<exists>E. E\<subseteq>D \<and> E \<lesssim> nat \<and> preden(cells(Y),pair_le,E)"
    by (rule exI[of _ ?E], intro conjI e counted_image ready)
qed

theorem exact_test: "(\<forall>Y. third(cells(Y),pair_le)) \<longleftrightarrow> choices"
proof
  assume all: "\<forall>Y. third(cells(Y),pair_le)"
  show choices by (rule products_imply_choices, rule spec[OF all])
next
  assume ac: choices
  show "\<forall>Y. third(cells(Y),pair_le)" by (rule allI, rule choices_imply_products[OF ac])
qed

end
