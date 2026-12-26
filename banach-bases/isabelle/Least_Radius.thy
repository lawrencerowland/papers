theory Least_Radius
  imports Finite_Centres
begin

section \<open>A bounded, nonempty set of words has a least covering radius\<close>

definition radii :: "[i,i,i,i]\<Rightarrow>i" where
 "radii(I,D,h,S) \<equiv> {n\<in>nat. centres(I,D,h,S,n)\<noteq>0}"

lemma short_of_succ:
  assumes fin: "Finite(A)" and n: "n\<in>nat" and low: "\<not> succ(n) \<lesssim> A"
  shows "A \<lesssim> n"
proof -
  obtain m where m: "m\<in>nat" and count: "A\<approx>m"
    using fin unfolding Finite_def by blast
  have nope: "n\<notin>m"
  proof
    assume hit: "n\<in>m"
    have sub: "succ(n)\<subseteq>m" by (rule Ord_succ_subsetI[OF hit nat_into_Ord[OF m]])
    have "succ(n) \<lesssim> A" by (rule lepoll_trans[OF subset_imp_lepoll[OF sub]
      eqpoll_imp_lepoll[OF eqpoll_sym[OF count]]])
    thus False using low by contradiction
  qed
  have sub: "m\<subseteq>n"
    using Ord_linear[OF nat_into_Ord[OF m] nat_into_Ord[OF n]] nope
    by (auto intro: Ord_trans[OF _ _ nat_into_Ord[OF n]])
  show ?thesis by (rule lepoll_trans[OF eqpoll_imp_lepoll[OF count] subset_imp_lepoll[OF sub]])
qed

lemma first_no_previous:
  assumes a: "first(succ(n),R,Memrel(nat))"
  shows "n\<notin>R"
proof
  assume n: "n\<in>R"
  have neq: "n\<noteq>succ(n)" by (rule not_sym, rule succ_neq_self)
  have "\<langle>succ(n),n\<rangle>\<in>Memrel(nat)" using a n neq unfolding first_def by blast
  hence inward: "succ(n)\<in>n" by simp
  show False by (rule mem_asym[where a="succ(n)" and b=n and P=False], rule inward, rule succI1)
qed

lemma radius_tight:
  assumes s: "S\<subseteq>chart(I,D,h)" and a: "a\<in>S"
    and r: "first(r,radii(I,D,h,S),Memrel(nat))"
    and z: "z\<in>chart(I,D,h)"
  shows "\<exists>x\<in>S. r \<lesssim> mismatch(I,z,x)"
proof -
  have rn: "r\<in>nat" using first_is_elem[OF r] unfolding radii_def by blast
  show ?thesis using rn
  proof (cases rule: natE)
    case 0
    have "0\<subseteq>mismatch(I,z,a)" by blast
    hence "r \<lesssim> mismatch(I,z,a)" using 0 by (auto intro: subset_imp_lepoll)
    thus ?thesis using a by blast
  next
    case (succ n)
    have min: "n\<notin>radii(I,D,h,S)" by (rule first_no_previous, subst succ(2)[symmetric], rule r)
    show ?thesis
    proof (rule ccontr)
      assume no: "\<not>(\<exists>x\<in>S. r \<lesssim> mismatch(I,z,x))"
      have cover: "covers(I,S,n,z)"
      proof (unfold covers_def, rule ballI)
        fix x assume x: "x\<in>S"
        have fin: "Finite(mismatch(I,z,x))" by (rule mismatch_finite[OF z subsetD[OF s x]])
        have small: "\<not> succ(n) \<lesssim> mismatch(I,z,x)" using no succ(2) x by auto
        show "mismatch(I,z,x) \<lesssim> n" by (rule short_of_succ[OF fin succ(1) small])
      qed
      have "z\<in>centres(I,D,h,S,n)" unfolding centres_def using cover z by blast
      hence "n\<in>radii(I,D,h,S)" using succ(1) unfolding radii_def by blast
      thus False using min by contradiction
    qed
  qed
qed

theorem bounded_words:
  assumes s: "S\<subseteq>chart(I,D,h)" and a: "a\<in>S"
    and k: "k\<in>nat" and diameter: "\<And>x y. \<lbrakk>x\<in>S; y\<in>S\<rbrakk> \<Longrightarrow> mismatch(I,x,y) \<lesssim> k"
  shows "\<exists>r\<in>nat. centres(I,D,h,S,r)\<noteq>0 \<and>
         (\<forall>n\<in>r. centres(I,D,h,S,n)=0) \<and>
         (\<forall>u\<in>S. Finite({j\<in>I. \<exists>w\<in>centres(I,D,h,S,r). w`j\<noteq>u`j}))"
proof -
  let ?R = "radii(I,D,h,S)"
  have cov: "covers(I,S,k,a)" unfolding covers_def using diameter[OF a] by blast
  have ac: "a\<in>centres(I,D,h,S,k)" unfolding centres_def using s a cov by blast
  have sub: "?R\<subseteq>nat" and ne: "?R\<noteq>0" using ac k unfolding radii_def by blast+
  obtain r where r: "first(r,?R,Memrel(nat))"
    using well_ord_imp_ex1_first[OF well_ord_Memrel[OF Ord_nat] sub ne] by blast
  have rn: "r\<in>nat" and rc: "centres(I,D,h,S,r)\<noteq>0"
    using first_is_elem[OF r] unfolding radii_def by blast+
  have tight: "\<And>z. z\<in>chart(I,D,h) \<Longrightarrow> \<exists>x\<in>S. r \<lesssim> mismatch(I,z,x)"
    by (rule radius_tight[OF s a r])
  interpret H: hamming I D h S r by (unfold_locales, rule s, rule rn, rule tight, assumption)
  have lowest: "\<forall>n\<in>r. centres(I,D,h,S,n)=0"
  proof (rule ballI, rule ccontr)
    fix n assume nr: "n\<in>r" and pos: "centres(I,D,h,S,n)\<noteq>0"
    have nn: "n\<in>nat" by (rule Ord_trans[OF nr rn Ord_nat])
    have nR: "n\<in>?R" using nn pos unfolding radii_def by blast
    have neq: "n\<noteq>r" by (rule mem_imp_not_eq[OF nr])
    have "\<langle>r,n\<rangle>\<in>Memrel(nat)" using r nR neq unfolding first_def by blast
    hence "r\<in>n" by simp
    show False by (rule mem_irrefl[OF Ord_trans[OF nr \<open>r\<in>n\<close> nat_into_Ord[OF nn]]])
  qed
  have fin: "\<forall>u\<in>S. Finite({j\<in>I. \<exists>w\<in>centres(I,D,h,S,r). w`j\<noteq>u`j})"
    by (rule ballI, rule H.all_centres_finite, assumption)
  show ?thesis by (rule bexI[where x=r], rule conjI[OF rc conjI[OF lowest fin]], rule rn)
qed

end
