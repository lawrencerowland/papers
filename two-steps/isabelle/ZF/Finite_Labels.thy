section \<open>Coding finite traces on a countable set in ZF\<close>
theory Finite_Labels imports Region_Tools
begin

definition label_list :: "[i,i,i]\<Rightarrow>i" where
  "label_list(f,h,l) \<equiv> list_rec(0,\<lambda>x t n. succ(h`\<langle>f`x,n\<rangle>),l)"

lemma natural_pairing: "\<exists>h. h\<in>inj(nat\<times>nat,nat)"
  by (rule eqpoll_imp_lepoll[OF InfCard_square_eqpoll[OF InfCard_nat], unfolded lepoll_def])

lemma label_empty [simp]: "label_list(f,h,[])=0" by (simp add: label_list_def)
lemma label_cons [simp]: "label_list(f,h,Cons(x,l))=succ(h`\<langle>f`x,label_list(f,h,l)\<rangle>)"
  by (simp add: label_list_def)

lemma finite_listed:
  assumes a: "F\<in>Fin(E)"
  shows "\<exists>l\<in>list(E). set_of_list(l)=F"
using a proof (induct rule: Fin_induct)
  case 0
  show ?case by (rule bexI[where x="[]"], simp_all)
next
  case (cons x F)
  obtain l where l: "l\<in>list(E)" and f: "set_of_list(l)=F" using cons.hyps(4) by blast
  show ?case by (rule bexI[where x="Cons(x,l)"], simp add: f, use l cons.hyps(1) in auto)
qed

lemma label_natural:
  assumes f: "f\<in>inj(E,nat)" and h: "h\<in>inj(nat\<times>nat,nat)" and l: "l\<in>list(E)"
  shows "label_list(f,h,l)\<in>nat"
using l proof (induct rule: list.induct)
  case Nil
  show ?case by simp
next
  case (Cons x l)
  show ?case by (subst label_cons, rule nat_succI, rule apply_type[OF inj_is_fun[OF h]],
    rule SigmaI[OF apply_type[OF inj_is_fun[OF f] Cons.hyps(1)] Cons.hyps(3)])
qed

lemma label_unique:
  assumes f: "f\<in>inj(E,nat)" and h: "h\<in>inj(nat\<times>nat,nat)" and l: "l\<in>list(E)"
  shows "\<forall>m\<in>list(E). label_list(f,h,l)=label_list(f,h,m) \<longrightarrow> l=m"
using l proof (induct rule: list.induct)
  case Nil
  show ?case by (intro ballI, erule list.cases, simp_all)
next
  case (Cons x l)
  show ?case
  proof (intro ballI impI)
    fix m assume m: "m\<in>list(E)" and t: "label_list(f,h,Cons(x,l))=label_list(f,h,m)"
    obtain y k where e: "m=Cons(y,k)" and y: "y\<in>E" and k: "k\<in>list(E)"
      using m t by (cases rule: list.cases, auto)
    have z: "h`\<langle>f`x,label_list(f,h,l)\<rangle>=h`\<langle>f`y,label_list(f,h,k)\<rangle>" using t by (simp add: e)
    have r: "\<langle>f`x,label_list(f,h,l)\<rangle>=\<langle>f`y,label_list(f,h,k)\<rangle>"
      by (rule inj_apply_equality[OF h z], rule SigmaI[OF apply_type[OF inj_is_fun[OF f] Cons.hyps(1)] label_natural[OF f h Cons.hyps(2)]],
        rule SigmaI[OF apply_type[OF inj_is_fun[OF f] y] label_natural[OF f h k]])
    have u: "f`x=f`y" and v: "label_list(f,h,l)=label_list(f,h,k)" using r by simp_all
    have a: "x=y" by (rule inj_apply_equality[OF f u Cons.hyps(1) y])
    have b: "l=k" by (rule mp[OF bspec[OF Cons.hyps(3) k] v])
    show "Cons(x,l)=m" by (simp add: a b e)
  qed
qed

lemma numbered_by:
  assumes c: "\<And>x. x\<in>A \<Longrightarrow> \<exists>n\<in>nat. C(x,n)"
    and h: "\<And>x y n. \<lbrakk>x\<in>A; y\<in>A; n\<in>nat; C(x,n); C(y,n)\<rbrakk> \<Longrightarrow> x=y"
  shows "A \<lesssim> nat"
proof -
  let ?i = "\<lambda>x. \<mu> n. n\<in>nat \<and> C(x,n)"
  have g: "\<And>x. x\<in>A \<Longrightarrow> ?i(x)\<in>nat \<and> C(x,?i(x))"
  proof -
    fix x assume x: "x\<in>A"
    obtain n where n: "n\<in>nat" and z: "C(x,n)" using c[OF x] by blast
    show "?i(x)\<in>nat \<and> C(x,?i(x))" by (rule LeastI[where i=n], rule conjI[OF n z], rule Ord_in_Ord[OF Ord_nat n])
  qed
  have t: "(\<lambda>x\<in>A. ?i(x))\<in>A->nat" by (rule lam_type, erule g[THEN conjunct1])
  have i: "(\<lambda>x\<in>A. ?i(x))\<in>inj(A,nat)"
  proof (unfold inj_def, intro CollectI[OF t] ballI impI)
    fix x y assume x: "x\<in>A" and y: "y\<in>A" and e: "(\<lambda>x\<in>A. ?i(x))`x=(\<lambda>x\<in>A. ?i(x))`y"
    have u: "?i(x)=?i(y)" using e by (simp only: beta[OF x] beta[OF y])
    have k: "C(y,?i(x))" by (subst u, rule conjunct2[OF g[OF y]])
    show "x=y" by (rule h[OF x y conjunct1[OF g[OF x]] conjunct2[OF g[OF x]] k])
  qed
  show "A \<lesssim> nat" unfolding lepoll_def using i by blast
qed

theorem finite_labels:
  assumes a: "E \<lesssim> nat"
  shows "Fin(E) \<lesssim> nat"
proof -
  obtain f where f: "f\<in>inj(E,nat)" using a unfolding lepoll_def by blast
  obtain h where h: "h\<in>inj(nat\<times>nat,nat)" using natural_pairing by blast
  let ?z = "\<lambda>F k. \<exists>l\<in>list(E). set_of_list(l)=F \<and> label_list(f,h,l)=k"
  show ?thesis
  proof (rule numbered_by[where C="?z"])
    fix x assume x: "x\<in>Fin(E)"
    obtain l where l: "l\<in>list(E)" and e: "set_of_list(l)=x" using finite_listed[OF x] by blast
    show "\<exists>n\<in>nat. ?z(x,n)" by (rule bexI[OF _ label_natural[OF f h l]], rule bexI[OF _ l], simp add: e)
  next
    fix x y n assume "x\<in>Fin(E)" and "y\<in>Fin(E)" and "n\<in>nat" and a: "?z(x,n)" and b: "?z(y,n)"
    obtain l where l: "l\<in>list(E)" and i: "set_of_list(l)=x" and u: "label_list(f,h,l)=n" using a by blast
    obtain m where m: "m\<in>list(E)" and j: "set_of_list(m)=y" and v: "label_list(f,h,m)=n" using b by blast
    have e: "l=m" by (rule mp[OF bspec[OF label_unique[OF f h l] m] trans[OF u sym[OF v]]])
    show "x=y" using i j e by simp
  qed
qed

end
