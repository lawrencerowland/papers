theory Ordered_Tests
  imports Finite_Codes
begin

lemma finite_image_decode:
  assumes j: "f\<in>inj(A,B)" and s: "S\<in>Fin(A)"
  shows "{converse(f)`y. y\<in>{f`x. x\<in>S}}=S"
proof (rule equalityI)
  show "{converse(f)`y. y\<in>{f`x. x\<in>S}}\<subseteq>S"
  proof (rule subsetI)
    fix a assume a: "a\<in>{converse(f)`y. y\<in>{f`x. x\<in>S}}"
    obtain x where x: "x\<in>S" and eq: "a=converse(f)`(f`x)" using a by (blast 8)
    have xt: "x\<in>A" by (rule subsetD[OF FinD[OF s] x])
    show "a\<in>S" by (simp only: eq left_inverse[OF j xt] x)
  qed
  show "S\<subseteq>{converse(f)`y. y\<in>{f`x. x\<in>S}}"
  proof (rule subsetI)
    fix x assume x: "x\<in>S"
    have xt: "x\<in>A" by (rule subsetD[OF FinD[OF s] x])
    have z: "f`x\<in>{f`t. t\<in>S}" by (rule RepFunI[OF x])
    have "converse(f)`(f`x)\<in>{converse(f)`y. y\<in>{f`a. a\<in>S}}" by (rule RepFunI[OF z])
    thus "x\<in>{converse(f)`y. y\<in>{f`a. a\<in>S}}" by (simp only: left_inverse[OF j xt])
  qed
qed

lemma fin_injection:
  assumes j: "f\<in>inj(A,B)"
  shows "Fin(A) \<lesssim> Fin(B)"
proof -
  let ?g = "\<lambda>S\<in>Fin(A). {f`x. x\<in>S}"
  have g: "?g\<in>inj(Fin(A),Fin(B))"
  proof (rule lam_injective[where d="\<lambda>T. {converse(f)`y. y\<in>T}"])
    fix S assume s: "S\<in>Fin(A)"
    have f: "Finite({f`x. x\<in>S})" by (rule Finite_RepFun[OF Fin_into_Finite[OF s]])
    have each: "\<And>x. x\<in>S \<Longrightarrow> f`x\<in>B" by (rule apply_type[OF inj_is_fun[OF j] subsetD[OF FinD[OF s]]], assumption)
    show "{f`x. x\<in>S}\<in>Fin(B)" by (rule Finite_Fin[OF f], blast intro: each)
  next
    fix S assume s: "S\<in>Fin(A)"
    show "{converse(f)`y. y\<in>{f`x. x\<in>S}}=S" by (rule finite_image_decode[OF j s])
  qed
  show ?thesis unfolding lepoll_def using g by blast
qed

lemma well_ord_finites:
  assumes w: "well_ord(A,r)"
  shows "\<exists>s. well_ord(Fin(A),s)"
  by (rule lepoll_well_ord[OF fin_injection[OF bij_is_inj[OF ordermap_bij[OF w]]]
      finite_codes_wo[OF Ord_ordertype[OF w]]])

section \<open>Well-orderable palettes\<close>

definition wo_set :: "i\<Rightarrow>o" where "wo_set(A) \<equiv> \<exists>r. well_ord(A,r)"

lemma woP: "well_ord(A,r) \<Longrightarrow> wo_set(A)"
  unfolding wo_set_def by blast

lemma wo_ord: "Ord(A) \<Longrightarrow> wo_set(A)"
  by (rule woP, rule well_ord_Memrel, assumption)

lemma wo_nat [simp]: "wo_set(nat)" by (rule wo_ord, rule Ord_nat)

lemma wo_small: "\<lbrakk>A \<lesssim> B; wo_set(B)\<rbrakk> \<Longrightarrow> wo_set(A)"
  unfolding wo_set_def by (blast intro: lepoll_well_ord)

lemma wo_sub: "\<lbrakk>A\<subseteq>B; wo_set(B)\<rbrakk> \<Longrightarrow> wo_set(A)"
  by (rule wo_small, rule subset_imp_lepoll, assumption+)

lemma wo_pair: "\<lbrakk>wo_set(A); wo_set(B)\<rbrakk> \<Longrightarrow> wo_set(A\<times>B)"
  unfolding wo_set_def by (blast intro: well_ord_rmult)

lemma wo_sum: "\<lbrakk>wo_set(A); wo_set(B)\<rbrakk> \<Longrightarrow> wo_set(A+B)"
  unfolding wo_set_def by (blast intro: well_ord_radd)

lemma wo_fin: "wo_set(A) \<Longrightarrow> wo_set(Fin(A))"
  unfolding wo_set_def by (blast intro: well_ord_finites)

definition earliest :: "[i,i]\<Rightarrow>i" where
  "earliest(r,A) \<equiv> (THE a. first(a,A,r))"

lemma earliest_in: "\<lbrakk>well_ord(Q,r); A\<subseteq>Q; A\<noteq>0\<rbrakk> \<Longrightarrow> earliest(r,A)\<in>A"
  unfolding earliest_def by (rule first_is_elem, rule theI, rule well_ord_imp_ex1_first, assumption+)

lemma earliest_where:
  assumes w: "well_ord(Q,r)" and n: "\<exists>a\<in>Q. P(a)"
  shows "earliest(r,{a\<in>Q. P(a)})\<in>Q \<and> P(earliest(r,{a\<in>Q. P(a)}))"
proof -
  have t: "earliest(r,{a\<in>Q. P(a)})\<in>{a\<in>Q. P(a)}" by (rule earliest_in[OF w], blast, use n in blast)
  show ?thesis using CollectD1[OF t] CollectD2[OF t] by blast
qed

definition tests :: "i\<Rightarrow>i" where "tests(A) \<equiv> Fin(A) \<times> Fin(A)"
definition isolates :: "[i,i,i]\<Rightarrow>o" where
  "isolates(t,S,x) \<equiv> x\<in>S \<and> x\<inter>fst(t)=snd(t) \<and> (\<forall>y\<in>S. y\<inter>fst(t)=snd(t) \<longrightarrow> y=x)"

lemma wo_tests: "wo_set(A) \<Longrightarrow> wo_set(tests(A))"
  unfolding tests_def by (rule wo_pair, rule wo_fin, assumption, rule wo_fin, assumption)

lemma iso_unique:
  "\<lbrakk>isolates(t,S,x); isolates(t,S,y)\<rbrakk> \<Longrightarrow> x=y"
  unfolding isolates_def by blast

lemma test_support:
  assumes s: "S\<in>Fin(Pow(A))" and x: "x\<subseteq>A"
  shows "\<exists>J\<in>Fin(A). \<forall>y\<in>S. y\<inter>J=x\<inter>J \<longrightarrow> y=x"
  using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by (blast intro: Fin.emptyI)
next
  case (cons a S)
  obtain J where j: "J\<in>Fin(A)" and u: "\<forall>y\<in>S. y\<inter>J=x\<inter>J \<longrightarrow> y=x"
    using cons.hyps(4) by blast
  show ?case
  proof (cases "a=x")
    case True
    then show ?thesis using j u by blast
  next
    case False
    have a: "a\<subseteq>A" using cons.hyps(1) by blast
    obtain i where i: "i\<in>A" and d: "i\<in>(a-x)\<union>(x-a)" using False a x by blast
    have n: "a\<inter>cons(i,J)\<noteq>x\<inter>cons(i,J)"
    proof
      assume ne: "a\<inter>cons(i,J)=x\<inter>cons(i,J)"
      have "i\<in>a\<inter>cons(i,J) \<longleftrightarrow> i\<in>x\<inter>cons(i,J)" by (simp only: ne)
      with d show False by auto
    qed
    have eq: "\<And>y. y\<inter>cons(i,J)=x\<inter>cons(i,J) \<Longrightarrow> y\<inter>J=x\<inter>J"
    proof -
      fix y assume h: "y\<inter>cons(i,J)=x\<inter>cons(i,J)"
      have "y\<inter>J=(y\<inter>cons(i,J))\<inter>J" by blast
      also have "...=(x\<inter>cons(i,J))\<inter>J" by (simp only: h)
      also have "...=x\<inter>J" by blast
      finally show "y\<inter>J=x\<inter>J" .
    qed
    show ?thesis by (rule bexI[where x="cons(i,J)"], use eq u n in blast, rule Fin.consI[OF i j])
  qed
qed

lemma test_exists:
  assumes s: "S\<in>Fin(Pow(A))" and x: "x\<in>S"
  shows "\<exists>t\<in>tests(A). isolates(t,S,x)"
proof -
  obtain J where j: "J\<in>Fin(A)" and u: "\<forall>y\<in>S. y\<inter>J=x\<inter>J \<longrightarrow> y=x"
    using test_support[OF s PowD[OF subsetD[OF FinD[OF s] x]]] by blast
  have a: "\<langle>J,x\<inter>J\<rangle>\<in>tests(A)" unfolding tests_def by (rule SigmaI[OF j], rule Fin_IntI2[OF j])
  have b: "isolates(\<langle>J,x\<inter>J\<rangle>,S,x)" unfolding isolates_def by (simp only: fst_conv snd_conv, use x u in blast)
  show ?thesis using b a by blast
qed

end
