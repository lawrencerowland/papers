section \<open>The use of dependent choice\<close>
theory Countable_Picks imports Count_Regions
begin

text \<open>DC is a formula used as an explicit premise. It has no role
  in the preceding count of antichains.\<close>

definition dependent_steps :: o where
  "dependent_steps \<equiv> \<forall>H r. H\<noteq>0 \<longrightarrow> (\<forall>x\<in>H. \<exists>y\<in>H. \<langle>x,y\<rangle>\<in>r) \<longrightarrow>
    (\<forall>x\<in>H. \<exists>f\<in>nat->H. f`0=x \<and> (\<forall>n\<in>nat. \<langle>f`n,f`succ(n)\<rangle>\<in>r))"

lemma pick_from_numbers:
  assumes d: "dependent_steps" and a: "\<And>n. n\<in>nat \<Longrightarrow> \<exists>y\<in>Y. R(n,y)"
  shows "\<exists>f\<in>nat->Y. \<forall>n\<in>nat. R(n,f`n)"
proof -
  let ?H = "{v\<in>nat\<times>Y. R(fst(v),snd(v))}"
  let ?r = "{p\<in>?H\<times>?H. fst(snd(p))=succ(fst(fst(p)))}"
  obtain y where y: "y\<in>Y" and b: "R(0,y)" using a[OF nat_0I] by blast
  have i: "\<langle>0,y\<rangle>\<in>?H" by (simp add: y b)
  have s: "\<forall>x\<in>?H. \<exists>z\<in>?H. \<langle>x,z\<rangle>\<in>?r"
  proof (intro ballI)
    fix x assume x: "x\<in>?H"
    have n: "succ(fst(x))\<in>nat" using x by auto
    obtain z where z: "z\<in>Y" and j: "R(succ(fst(x)),z)" using a[OF n] by blast
    have l: "\<langle>succ(fst(x)),z\<rangle>\<in>?H" by (rule CollectI[OF SigmaI[OF n z]], simp add: j)
    show "\<exists>w\<in>?H. \<langle>x,w\<rangle>\<in>?r" by (rule bexI[OF _ l], rule CollectI[OF SigmaI[OF x l]], simp)
  qed
  have t: "?H\<noteq>0" using i by blast
  obtain g where g: "g\<in>nat->?H" and j: "g`0=\<langle>0,y\<rangle>" and k: "\<forall>n\<in>nat. \<langle>g`n,g`succ(n)\<rangle>\<in>?r"
    using d[unfolded dependent_steps_def, rule_format, OF t s[rule_format] i] by blast
  have p: "\<And>n. n\<in>nat \<Longrightarrow> fst(g`n)=n"
  proof -
    fix n assume n: "n\<in>nat"
    then show "fst(g`n)=n"
    proof (induct rule: nat_induct)
      case 0
      show ?case by (simp add: j)
    next
      case (succ n)
      show ?case using CollectD2[OF bspec[OF k succ.hyps(1)]] by (simp add: succ.hyps(2))
    qed
  qed
  have f: "(\<lambda>n\<in>nat. snd(g`n))\<in>nat->Y" by (rule lam_type, erule apply_type[OF g, THEN CollectD1, THEN snd_type])
  show ?thesis
  proof (rule bexI[OF _ f], intro ballI)
    fix n assume n: "n\<in>nat"
    show "R(n,(\<lambda>n\<in>nat. snd(g`n))`n)" using CollectD2[OF apply_type[OF g n]] by (simp add: n p[OF n])
  qed
qed

lemma pick_from_countable:
  assumes d: "dependent_steps" and t: "I \<lesssim> nat" and a: "\<And>i. i\<in>I \<Longrightarrow> \<exists>y\<in>Y. R(i,y)"
  shows "\<exists>f. \<forall>i\<in>I. R(i,f`i)"
proof -
  obtain j where j: "j\<in>inj(I,nat)" using t unfolding lepoll_def by blast
  let ?A = "\<lambda>n y. \<forall>i\<in>I. j`i=n \<longrightarrow> R(i,y)"
  have h: "\<And>n. n\<in>nat \<Longrightarrow> \<exists>y\<in>cons(0,Y). ?A(n,y)"
  proof -
    fix n assume "n\<in>nat"
    show "\<exists>y\<in>cons(0,Y). ?A(n,y)"
    proof (cases "\<exists>i\<in>I. j`i=n")
      case False
      then show ?thesis by blast
    next
      case True
      then obtain i where i: "i\<in>I" and e: "j`i=n" by blast
      obtain y where y: "y\<in>Y" and v: "R(i,y)" using a[OF i] by blast
      have s: "\<And>z. \<lbrakk>z\<in>I; j`z=n\<rbrakk> \<Longrightarrow> z=i"
      proof -
        fix z assume z: "z\<in>I" and w: "j`z=n"
        show "z=i" by (rule inj_apply_equality[OF j trans[OF w sym[OF e]] z i])
      qed
      show ?thesis by (rule bexI[where x=y], intro ballI impI, subst s, assumption+, rule v, use y in blast)
    qed
  qed
  have step: "\<exists>g\<in>nat->cons(0,Y). \<forall>n\<in>nat. ?A(n,g`n)" by (rule pick_from_numbers[OF d], erule h)
  obtain g where z: "\<forall>n\<in>nat. ?A(n,g`n)" using step by blast
  show ?thesis
  proof (rule exI[where x="\<lambda>i\<in>I. g`(j`i)"], intro ballI)
    fix i assume i: "i\<in>I"
    show "R(i,(\<lambda>k\<in>I. g`(j`k))`i)" by (subst beta[OF i],
      rule mp[OF bspec[OF bspec[OF z apply_type[OF inj_is_fun[OF j] i]] i] refl])
  qed
qed

lemma number_each:
  assumes d: "dependent_steps" and t: "I \<lesssim> nat" and a: "\<And>i. i\<in>I \<Longrightarrow> F(i) \<lesssim> nat"
  shows "\<exists>f. \<forall>i\<in>I. f`i\<in>inj(F(i),nat)"
proof (rule pick_from_countable[OF d t, where Y="(\<Union>i\<in>I. inj(F(i),nat))"])
  fix i assume i: "i\<in>I"
  show "\<exists>y\<in>(\<Union>i\<in>I. inj(F(i),nat)). y\<in>inj(F(i),nat)" using a[OF i] i unfolding lepoll_def by blast
qed

lemma DC_countable_union:
  assumes d: "dependent_steps" and t: "I \<lesssim> nat" and a: "\<And>i. i\<in>I \<Longrightarrow> F(i) \<lesssim> nat"
  shows "(\<Union>i\<in>I. F(i)) \<lesssim> nat"
proof -
  have h0: "\<exists>f. \<forall>i\<in>I. f`i\<in>inj(F(i),nat)" by (rule number_each[OF d t], erule a)
  obtain f where f: "\<forall>i\<in>I. f`i\<in>inj(F(i),nat)" using h0 by blast
  obtain g where g: "g\<in>inj(I,nat)" using t unfolding lepoll_def by blast
  obtain h where h: "h\<in>inj(nat\<times>nat,nat)" using natural_pairing by blast
  let ?C = "\<lambda>x n. \<exists>i\<in>I. x\<in>F(i) \<and> h`\<langle>g`i,(f`i)`x\<rangle>=n"
  have b: "\<And>i x. \<lbrakk>i\<in>I; x\<in>F(i)\<rbrakk> \<Longrightarrow> \<langle>g`i,(f`i)`x\<rangle>\<in>nat\<times>nat"
  proof -
    fix i x assume i: "i\<in>I" and x: "x\<in>F(i)"
    show "\<langle>g`i,(f`i)`x\<rangle>\<in>nat\<times>nat" by (rule SigmaI[OF apply_type[OF inj_is_fun[OF g] i]
      apply_type[OF inj_is_fun[OF bspec[OF f i]] x]])
  qed
  show ?thesis
  proof (rule numbered_by[where C="?C"])
    fix x assume x: "x\<in>(\<Union>i\<in>I. F(i))"
    obtain i where i: "i\<in>I" and u: "x\<in>F(i)" using x by blast
    show "\<exists>n\<in>nat. ?C(x,n)" by (rule bexI[OF _ apply_type[OF inj_is_fun[OF h] b[OF i u]]], use i u in blast)
  next
    fix x y n assume "x\<in>(\<Union>i\<in>I. F(i))" and "y\<in>(\<Union>i\<in>I. F(i))" and "n\<in>nat" and v: "?C(x,n)" and w: "?C(y,n)"
    obtain i where i: "i\<in>I" and l: "x\<in>F(i)" and p: "h`\<langle>g`i,(f`i)`x\<rangle>=n" using v by blast
    obtain j where j: "j\<in>I" and m: "y\<in>F(j)" and q: "h`\<langle>g`j,(f`j)`y\<rangle>=n" using w by blast
    have e: "\<langle>g`i,(f`i)`x\<rangle>=\<langle>g`j,(f`j)`y\<rangle>"
      by (rule inj_apply_equality[OF h trans[OF p sym[OF q]] b[OF i l] b[OF j m]])
    have s: "g`i=g`j" and r: "(f`i)`x=(f`j)`y" using e by simp_all
    have k: "i=j" by (rule inj_apply_equality[OF g s i j])
    show "x=y" by (rule inj_apply_equality[OF bspec[OF f j] _ _ m], use r l in \<open>simp_all only: k\<close>)
  qed
qed

end
