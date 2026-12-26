theory Finite_Codes
  imports ZF
begin

section \<open>The well-order by last difference\<close>

definition before_code :: "[i,i]\<Rightarrow>o" where
  "before_code(A,B) \<equiv> \<exists>b\<in>B. b\<notin>A \<and> (\<forall>a\<in>A. a\<notin>B \<longrightarrow> a\<in>b)"

definition code_order :: "i \<Rightarrow> i" where
  "code_order(t) \<equiv> {p\<in>Fin(t)\<times>Fin(t). before_code(fst(p),snd(p))}"

lemma largest_elt:
  assumes o: "Ord(t)" and f: "A\<in>Fin(t)" and nz: "A\<noteq>0"
  shows "\<exists>b\<in>A. A\<subseteq>succ(b)"
proof -
  have w: "well_ord(A,converse(Memrel(t)))"
    by (rule Finite_well_ord_converse[OF Fin_into_Finite[OF f]
          well_ord_subset[OF well_ord_Memrel[OF o] FinD[OF f]]])
  let ?b = "THE u. first(u,A,converse(Memrel(t)))"
  have f0: "first(?b,A,converse(Memrel(t)))" by (rule theI[OF well_ord_imp_ex1_first[OF w subset_refl nz]])
  have b: "?b\<in>A" by (rule first_is_elem[OF f0])
  have first: "\<forall>a\<in>A. a\<noteq>?b \<longrightarrow> \<langle>?b,a\<rangle>\<in>converse(Memrel(t))"
    unfolding first_def by (rule conjunct2[OF f0[unfolded first_def]])
  have sub: "A\<subseteq>succ(?b)" using first by auto
  show ?thesis by (rule bexI[where x="?b"], rule sub, rule b)
qed

lemma compare_code:
  assumes o: "Ord(t)" and a: "A\<in>Fin(t)" and b: "B\<in>Fin(t)"
  shows "before_code(A,B) \<or> A=B \<or> before_code(B,A)"
proof (cases "A=B")
  case True
  then show ?thesis by simp
next
  case False
  let ?D = "(A-B) \<union> (B-A)"
  have nz: "?D\<noteq>0" using False by (blast 8)
  have fin: "?D\<in>Fin(t)"
    by (rule Finite_Fin[OF _ _])
      (use Fin_into_Finite[OF a] Fin_into_Finite[OF b] FinD[OF a] FinD[OF b]
       in \<open>auto intro: Finite_Diff\<close>)
  obtain u where u: "u\<in>?D" and top: "?D\<subseteq>succ(u)" using largest_elt[OF o fin nz] by (blast 8)
  show ?thesis
  proof (cases "u\<in>B")
    case True
    have "u\<notin>A" using u True by (blast 8)
    moreover have "\<forall>v\<in>A. v\<notin>B \<longrightarrow> v\<in>u" using top True by (blast 8)
    ultimately show ?thesis using True unfolding before_code_def by (blast 8)
  next
    case False
    have "u\<in>A" using u False by (blast 8)
    moreover have "\<forall>v\<in>B. v\<notin>A \<longrightarrow> v\<in>u" using top False by (blast 8)
    ultimately show ?thesis using False unfolding before_code_def by (blast 8)
  qed
qed

lemma downward_box:
  assumes o: "Ord(t)" and a: "A\<subseteq>t" and b: "before_code(B,A)"
  shows "B\<subseteq>t"
proof -
  obtain j where j: "j\<in>A" and low: "\<forall>u\<in>B. u\<notin>A \<longrightarrow> u\<in>j" using b unfolding before_code_def by (blast 8)
  have jt: "j\<in>t" using a j by (blast 8)
  have sub: "j\<subseteq>t" by (rule OrdmemD[OF jt o])
  then show ?thesis using a low by (blast 8)
qed

lemma remove_top:
  assumes xy: "before_code(Y,X)" and i: "a\<in>X" and j: "a\<in>Y"
  shows "before_code(Y-{a},X-{a})"
  using xy i j unfolding before_code_def by (blast 8)

lemma codes_have_minima:
  assumes o: "Ord(t)" and sub: "Z\<subseteq>Fin(t)" and item: "u\<in>Z"
    and bad: "\<forall>x\<in>Z. \<exists>y\<in>Z. before_code(y,x)"
  shows False
  using o sub item bad
proof (induct t arbitrary: Z u rule: trans_induct)
  case (step t)
  note ord = step.hyps(1)
  note ih = step.hyps(2)
  note sub = step.prems(1)
  note item = step.prems(2)
  note bad = step.prems(3)
  have ui: "u\<in>Fin(t)" using sub item by (blast 8)
  have nz: "u\<noteq>0" using bspec[OF bad item] unfolding before_code_def by (blast 8)
  obtain a where au: "a\<in>u" and bound: "u\<subseteq>succ(a)" using largest_elt[OF ord ui nz] by (blast 8)
  have at: "a\<in>t" using au FinD[OF ui] by (blast 8)
  have oa: "Ord(a)" by (rule Ord_in_Ord[OF ord at])
  let ?S = "{x\<in>Z. x\<subseteq>a}"
  have empty: "?S=0"
  proof (rule equals0I)
    fix w assume w: "w\<in>?S"
    have small: "?S\<subseteq>Fin(a)"
    proof
      fix x assume x: "x\<in>?S"
      have "x\<in>Fin(t)" and "x\<subseteq>a" using x sub by (blast 8)+
      then show "x\<in>Fin(a)" by (blast intro: Finite_Fin Fin_into_Finite)
    qed
    have badS: "\<forall>x\<in>?S. \<exists>y\<in>?S. before_code(y,x)"
    proof (intro ballI)
      fix x assume x: "x\<in>?S"
      obtain y where y: "y\<in>Z" and pre: "before_code(y,x)" using x bad by (blast 8)
      have "y\<subseteq>a" by (rule downward_box[OF oa _ pre]) (use x in blast)
      thus "\<exists>y\<in>?S. before_code(y,x)" using y pre by (blast 8)
    qed
    show False by (rule ih[OF at small w badS])
  qed
  let ?B = "{x\<in>Z. x\<subseteq>succ(a)}"
  let ?L = "{x-{a}. x\<in>?B}"
  have with_top: "\<And>x. x\<in>?B \<Longrightarrow> a\<in>x" using empty by (blast 8)
  have lower: "?L\<subseteq>Fin(a)"
  proof
    fix l assume "l\<in>?L"
    then obtain x where x: "x\<in>?B" and l: "l=x-{a}" by (blast 8)
    have "Finite(x)" using sub x by (blast intro: Fin_into_Finite)
    then have "Finite(l)" using l by (simp add: Finite_Diff)
    moreover have "l\<subseteq>a" using l x by (blast 8)
    ultimately show "l\<in>Fin(a)" by (rule Finite_Fin)
  qed
  have member: "u-{a}\<in>?L" using item bound by (blast 8)
  have badL: "\<forall>l\<in>?L. \<exists>m\<in>?L. before_code(m,l)"
  proof (intro ballI)
    fix l assume "l\<in>?L"
    then obtain x where x: "x\<in>?B" and l: "l=x-{a}" by (blast 8)
    obtain y where y: "y\<in>Z" and pre: "before_code(y,x)" using x bad by (blast 8)
    have "y\<subseteq>succ(a)" by (rule downward_box[OF Ord_succ[OF oa] _ pre]) (use x in blast)
    then have yb: "y\<in>?B" using y by (blast 8)
    have "before_code(y-{a},x-{a})" by (rule remove_top[OF pre with_top[OF x] with_top[OF yb]])
    thus "\<exists>m\<in>?L. before_code(m,l)" using l yb by (blast 8)
  qed
  show False by (rule ih[OF at lower member badL])
qed

lemma finite_codes_wo:
  assumes o: "Ord(t)"
  shows "well_ord(Fin(t),code_order(t))"
proof (rule well_ordI)
  show "wf[Fin(t)](code_order(t))"
  proof (rule wf_onI)
    fix Z u
    assume sub: "Z\<subseteq>Fin(t)" and item: "u\<in>Z" and bad: "\<forall>x\<in>Z. \<exists>y\<in>Z. \<langle>y,x\<rangle>\<in>code_order(t)"
    have "\<forall>x\<in>Z. \<exists>y\<in>Z. before_code(y,x)" using bad unfolding code_order_def by auto
    then show False by (rule codes_have_minima[OF o sub item])
  qed
next
  show "linear(Fin(t),code_order(t))"
    unfolding linear_def code_order_def
    by (intro ballI, simp, rule compare_code[OF o], assumption+)
qed

end
