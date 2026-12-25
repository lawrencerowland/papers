theory ZF_Intervals
  imports ZF_Two_Steps
begin

section \<open>Least upper stages before countable choice\<close>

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

lemma counted_union:
  assumes ac: choices and small: "\<forall>n\<in>nat. S`n \<lesssim> nat"
  shows "(\<Union>n\<in>nat. S`n) \<lesssim> nat"
proof -
  let ?A = "\<lambda>n\<in>nat. inj(S`n,nat)"
  have live: "\<forall>n\<in>nat. ?A`n\<noteq>0"
  proof
    fix n assume n: "n\<in>nat"
    obtain f where f: "f\<in>inj(S`n,nat)" using bspec[OF small n] unfolding lepoll_def by blast
    have "f\<in>?A`n" using n f by simp
    then show "?A`n\<noteq>0" by blast
  qed
  obtain C where c: "C\<in>Pi(nat,\<lambda>n. ?A`n)"
    using ac[unfolded choices_def, THEN spec, THEN mp, OF live] by blast
  have code: "\<And>n. n\<in>nat \<Longrightarrow> C`n\<in>inj(S`n,nat)"
    by (frule apply_type[OF c], simp)
  let ?X = "\<Union>n\<in>nat. S`n"
  let ?i = "\<lambda>x. \<mu> n. n\<in>nat \<and> x\<in>S`n"
  have inside: "\<And>x. x\<in>?X \<Longrightarrow> ?i(x)\<in>nat \<and> x\<in>S`?i(x)"
  proof -
    fix x assume "x\<in>?X"
    then obtain n where n: "n\<in>nat" "x\<in>S`n" by blast
    show "?i(x)\<in>nat \<and> x\<in>S`?i(x)"
      by (rule LeastI[where P="\<lambda>n. n\<in>nat \<and> x\<in>S`n", OF conjI[OF n] nat_into_Ord[OF n(1)]])
  qed
  let ?j = "\<lambda>x. \<langle>?i(x), C`?i(x)`x\<rangle>"
  let ?d = "\<lambda>z. converse(C`fst(z))`snd(z)"
  have small2: "?X \<lesssim> nat \<times> nat"
    unfolding lepoll_def
  proof (rule exI[where x="\<lambda>x\<in>?X. ?j(x)"], rule lam_injective[where d="?d"])
    fix x assume x: "x\<in>?X"
    have i: "?i(x)\<in>nat" "x\<in>S`?i(x)" using inside[OF x] by auto
    show "?j(x)\<in>nat \<times> nat" by (rule SigmaI[OF i(1) apply_type[OF inj_is_fun[OF code[OF i(1)]] i(2)]])
  next
    fix x assume x: "x\<in>?X"
    have i: "?i(x)\<in>nat" "x\<in>S`?i(x)" using inside[OF x] by auto
    show "?d(?j(x))=x" using left_inverse[OF code[OF i(1)] i(2)] by simp
  qed
  show ?thesis by (rule lepoll_trans[OF small2 eqpoll_imp_lepoll[OF InfCard_square_eqpoll[OF InfCard_nat]]])
qed

locale stages =
  fixes U D :: i and works :: "[i,i,i]\<Rightarrow>o"
  assumes ord: "Ord(U)" and start: "0\<in>U"
    and step: "\<And>a. a\<in>U \<Longrightarrow> \<exists>b\<in>U. a\<in>b \<and> (\<exists>E\<in>Pow(D). works(a,b,E))"
begin

definition ready :: "[i,i]\<Rightarrow>o" where
  "ready(a,b) \<equiv> b\<in>U \<and> a\<in>b \<and> (\<exists>E\<in>Pow(D). works(a,b,E))"
definition next_stage :: "i\<Rightarrow>i" where
  "next_stage(a) \<equiv> (\<mu> b. ready(a,b))"
definition cutpoint :: "i\<Rightarrow>i" where
  "cutpoint(n) \<equiv> nat_rec(n,0,\<lambda>i a. next_stage(a))"

lemma next_works:
  assumes a: "a\<in>U"
  shows "ready(a,next_stage(a))"
proof -
  obtain b where b: "b\<in>U" "ready(a,b)" using step[OF a] unfolding ready_def by blast
  show ?thesis unfolding next_stage_def
    by (rule LeastI[where P="\<lambda>j. ready(a,j)", OF b(2) Ord_in_Ord[OF ord b(1)]])
qed

lemma point_in:
  assumes n: "n\<in>nat"
  shows "cutpoint(n)\<in>U"
  using n
proof (induct rule: nat_induct)
  case 0 show ?case by (simp add: cutpoint_def nat_rec_0 start)
next
  case (succ n)
  have h: "ready(cutpoint(n),next_stage(cutpoint(n)))" by (rule next_works[OF succ.hyps(2)])
  have "next_stage(cutpoint(n))\<in>U" using h unfolding ready_def by blast
  then show ?case using succ.hyps(1) by (simp add: cutpoint_def nat_rec_succ)
qed

lemma next_pair:
  assumes n: "n\<in>nat"
  shows "ready(cutpoint(n),cutpoint(succ(n)))"
  using next_works[OF point_in[OF n]] n by (simp add: cutpoint_def nat_rec_succ)

lemma climb:
  assumes n: "n\<in>nat"
  shows "cutpoint(n)\<in>cutpoint(succ(n))"
  using next_pair[OF n] unfolding ready_def by blast

theorem select_after_bounds:
  assumes ac: choices
  shows "\<exists>S. \<forall>n\<in>nat. S`n\<subseteq>D \<and> works(cutpoint(n),cutpoint(succ(n)),S`n)"
proof -
  let ?A = "\<lambda>n\<in>nat. {E\<in>Pow(D). works(cutpoint(n),cutpoint(succ(n)),E)}"
  have live: "\<forall>n\<in>nat. ?A`n\<noteq>0"
  proof
    fix n assume n: "n\<in>nat"
    obtain E where e: "E\<in>Pow(D)" "works(cutpoint(n),cutpoint(succ(n)),E)"
      using next_pair[OF n] unfolding ready_def by blast
    have "E\<in>?A`n" using n e by simp
    then show "?A`n\<noteq>0" by blast
  qed
  obtain S where s: "S\<in>Pi(nat,\<lambda>n. ?A`n)"
    using ac[unfolded choices_def, THEN spec, THEN mp, OF live] by blast
  show ?thesis
  proof (rule exI[of _ S], intro ballI)
    fix n assume n: "n\<in>nat"
    show "S`n\<subseteq>D \<and> works(cutpoint(n),cutpoint(succ(n)),S`n)"
      using apply_type[OF s n] n by simp
  qed
qed

lemma persist:
  assumes m: "m\<in>nat" and n: "n\<in>nat" and sub: "m\<subseteq>n" and x: "x\<in>cutpoint(m)"
  shows "x\<in>cutpoint(n)"
proof (rule nat_induct_from[where P="\<lambda>j. x\<in>cutpoint(j)", OF subset_imp_le[OF sub nat_into_Ord[OF n] nat_into_Ord[OF m]] m n x])
  fix i assume i: "i\<in>nat" and "m\<le>i" and ih: "x\<in>cutpoint(i)"
  have o: "Ord(cutpoint(succ(i)))" by (rule Ord_in_Ord[OF ord point_in[OF nat_succI[OF i]]])
  show "x\<in>cutpoint(succ(i))" by (rule subsetD[OF OrdmemD[OF climb[OF i] o] ih])
qed

lemma gap:
  assumes fin: "Finite(A)"
  shows "\<exists>n\<in>nat. A \<inter> (cutpoint(succ(n)) - cutpoint(n)) = 0"
proof -
  let ?P = "\<lambda>x n. x\<in>cutpoint(succ(n)) - cutpoint(n)"
  have local: "\<forall>x\<in>A. \<exists>b\<in>nat. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>?P(x,n)"
  proof
    fix x assume "x\<in>A"
    show "\<exists>b\<in>nat. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>?P(x,n)"
    proof (cases "\<exists>m\<in>nat. x\<in>cutpoint(m)")
      case True
      then obtain m where m: "m\<in>nat" "x\<in>cutpoint(m)" by blast
      show ?thesis by (rule bexI[OF _ m(1)], intro ballI impI)
        (use persist[OF m(1) _ _ m(2)] in blast)
    next
      case False
      then show ?thesis by (rule_tac x=0 in bexI, auto)
    qed
  qed
  obtain b where b: "b\<in>nat" "\<forall>x\<in>A. \<forall>n\<in>nat. b\<subseteq>n \<longrightarrow> \<not>?P(x,n)"
    using bounded_union[where P="?P", OF fin local] by blast
  show ?thesis by (rule bexI[OF _ b(1)]) (use b in blast)
qed

theorem interval_cover:
  fixes r :: "[i,i]\<Rightarrow>o" and supp :: "i\<Rightarrow>i"
  assumes ac: choices and sub: "D\<subseteq>P"
    and finite: "\<And>p. p\<in>P \<Longrightarrow> Finite(supp(p))"
    and combine: "\<And>p a b E. p\<in>P \<Longrightarrow> ready(a,b) \<Longrightarrow> E\<subseteq>D \<Longrightarrow> works(a,b,E) \<Longrightarrow>
        supp(p) \<inter> (b-a) = 0 \<Longrightarrow> \<exists>q\<in>E. \<exists>s\<in>P. r(s,p) \<and> r(s,q)"
  shows "\<exists>S. (\<forall>n\<in>nat. S`n\<subseteq>D \<and> works(cutpoint(n),cutpoint(succ(n)),S`n)) \<and>
              preden(P,r,\<Union>n\<in>nat. S`n)"
proof -
  obtain S where ok: "\<forall>n\<in>nat. S`n\<subseteq>D \<and> works(cutpoint(n),cutpoint(succ(n)),S`n)"
    using select_after_bounds[OF ac] by blast
  show ?thesis
  proof (rule exI[of _ S], rule conjI[OF ok], unfold preden_def, rule conjI)
    show "(\<Union>n\<in>nat. S`n)\<subseteq>P" using ok sub by blast
    show "\<forall>p\<in>P. \<exists>q\<in>(\<Union>n\<in>nat. S`n). \<exists>s\<in>P. r(s,p) \<and> r(s,q)"
    proof
      fix p assume p: "p\<in>P"
      obtain n where n: "n\<in>nat" "supp(p) \<inter> (cutpoint(succ(n))-cutpoint(n))=0"
        using gap[OF finite[OF p]] by blast
      have e: "S`n\<subseteq>D \<and> works(cutpoint(n),cutpoint(succ(n)),S`n)" by (rule bspec[OF ok n(1)])
      show "\<exists>q\<in>(\<Union>n\<in>nat. S`n). \<exists>s\<in>P. r(s,p) \<and> r(s,q)"
        using n(1) combine[OF p next_pair[OF n(1)] conjunct1[OF e] conjunct2[OF e] n(2)] by blast
    qed
  qed
qed

theorem interval_third:
  fixes r :: "[i,i]\<Rightarrow>o" and supp :: "i\<Rightarrow>i"
  assumes ac: choices and sub: "D\<subseteq>P"
    and finite: "\<And>p. p\<in>P \<Longrightarrow> Finite(supp(p))"
    and combine: "\<And>p a b E. p\<in>P \<Longrightarrow> ready(a,b) \<Longrightarrow> E\<subseteq>D \<Longrightarrow> works(a,b,E) \<Longrightarrow>
        supp(p) \<inter> (b-a) = 0 \<Longrightarrow> \<exists>q\<in>E. \<exists>s\<in>P. r(s,p) \<and> r(s,q)"
    and small: "\<And>a b E. works(a,b,E) \<Longrightarrow> E \<lesssim> nat"
  shows "\<exists>E. E\<subseteq>D \<and> E \<lesssim> nat \<and> preden(P,r,E)"
proof -
  have hit: "\<exists>S. (\<forall>n\<in>nat. S`n\<subseteq>D \<and> works(cutpoint(n),cutpoint(succ(n)),S`n)) \<and> preden(P,r,\<Union>n\<in>nat. S`n)"
    by (rule interval_cover[where supp=supp, OF ac sub], rule finite, assumption, rule combine, assumption+)
  then obtain S where ok: "\<forall>n\<in>nat. S`n\<subseteq>D \<and> works(cutpoint(n),cutpoint(succ(n)),S`n)"
    and den: "preden(P,r,\<Union>n\<in>nat. S`n)"
    by blast
  have size: "\<forall>n\<in>nat. S`n \<lesssim> nat"
    by (rule ballI, rule small, rule conjunct2[OF bspec[OF ok]], assumption)
  have incl: "(\<Union>n\<in>nat. S`n)\<subseteq>D" using ok by blast
  show ?thesis by (rule exI, rule conjI[OF incl conjI[OF counted_union[OF ac size] den]])
qed

end

end
