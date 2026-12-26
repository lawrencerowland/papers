theory Rational_Digits
 imports Limit_Arithmetic
begin

context real_field
begin
section \<open>Archimedean bounds from the least upper bound property\<close>

definition whole :: "i \<Rightarrow> i" where
  "whole(n) \<equiv> nat_rec(n,z0,\<lambda>k v. v+\<^sub>ku1)"
lemma whole0 [simp]: "whole(0)=z0" unfolding whole_def by (rule nat_rec_0)
lemma wholeS: "n\<in>nat \<Longrightarrow> whole(succ(n))=whole(n)+\<^sub>ku1" unfolding whole_def by (rule nat_rec_succ, assumption)
lemma whole_nn: "n\<in>nat \<Longrightarrow> z0\<le>\<^sub>kwhole(n)"
  by (induct n rule: nat_induct, simp, subst wholeS, assumption, rule kr_trans, assumption, rule kr_add_pos, rule kr, assumption, rule kr_one)
lemmas whole_in=kr[OF whole_nn]
lemma whole_pos:
  assumes n: "n\<in>nat"
  shows "z0<\<^sub>kwhole(succ(n))"
  by (subst wholeS[OF n], rule kr_kt[OF whole_nn[OF n] kt_add_pos[OF whole_in[OF n] kt_one]])
lemma whole_step:
  assumes n: "n\<in>nat" and x: "x\<in>K"
  shows "whole(succ(n))*\<^sub>kx=(whole(n)*\<^sub>kx)+\<^sub>kx"
  by (simp only: wholeS[OF n] km_dist_r[OF whole_in[OF n] k1 x] km_1[OF x])

theorem archimedean:
  assumes x: "z0<\<^sub>kx" and a: "a\<in>K"
  shows "\<exists>n\<in>nat. a<\<^sub>kwhole(n)*\<^sub>kx"
proof (rule ccontr)
  assume n: "\<not>(\<exists>n\<in>nat. a<\<^sub>kwhole(n)*\<^sub>kx)"
  let ?U="{whole(n)*\<^sub>kx. n\<in>nat}"
  note t=ktr[OF x]
  have h: "\<And>n. n\<in>nat \<Longrightarrow> whole(n)*\<^sub>kx\<le>\<^sub>ka" by (rule kr_not[OF a kmul[OF whole_in t]], assumption, use n in blast)
  have b: "boundedK(?U)" by (rule bounded_intro[where a="whole(0)*\<^sub>kx" and b=a], rule RepFunI[OF nat_0I],
       rule upper_intro[OF a], erule RepFunE, hypsubst, rule h, assumption)
  note u=sup_in[OF b]
  have l: "supK(?U)\<le>\<^sub>ksupK(?U)-\<^sub>kx"
  proof (rule sup_le[OF b ksub[OF u t]], erule RepFunE, hypsubst)
    fix i assume i: "i\<in>nat"
    show "whole(i)*\<^sub>kx\<le>\<^sub>ksupK(?U)-\<^sub>kx"
      by (rule kr_le_minus[OF kmul[OF whole_in[OF i] t] t], subst whole_step[OF i t,symmetric],
          rule sup_bounds[OF b], rule RepFunI[OF nat_succI[OF i]])
  qed
  have "supK(?U)+\<^sub>kx\<le>\<^sub>ksupK(?U)" by (rule kr_minus_right[OF u t l])
  thus False by (rule notE[OF kt_noteq[OF kt_add_pos[OF u x]]])
qed

lemma whole_above:
  assumes a: "a\<in>K"
  shows "\<exists>n\<in>nat. a<\<^sub>kwhole(n)"
  using archimedean[OF kt_one a] by (simp add: whole_in)

lemma whole_above_step:
  assumes a: "z0\<le>\<^sub>ka" and n: "n\<in>nat" and v: "a<\<^sub>kwhole(n)"
  shows "\<exists>m\<in>nat. whole(m)\<le>\<^sub>ka \<and> a<\<^sub>kwhole(succ(m))"
  using n v
proof (induct n rule: nat_induct)
  case 0
  have e: "a<\<^sub>kz0" using "0.prems" by simp
  show ?case by (rule notE[OF kt_noteq[OF e] a])
next
  case (succ m)
  show ?case
  proof (cases "whole(m)\<le>\<^sub>ka")
    case True
    show ?thesis by (rule bexI[where x=m], rule conjI[OF True succ.prems], rule succ.hyps(1))
  next
    case False
    show ?thesis by (rule succ.hyps(2)[OF kt_not[OF whole_in[OF succ.hyps(1)] kr[OF a] False]])
  qed
qed



definition fraction :: "[i,i]\<Rightarrow>i" where
  "fraction(m,n) \<equiv> quotientK(whole(succ(m)),whole(succ(n)))"

lemma fraction_pos: "\<lbrakk>m\<in>nat; n\<in>nat\<rbrakk> \<Longrightarrow> z0<\<^sub>kfraction(m,n)"
  unfolding fraction_def by (rule kq_pos[OF whole_pos whole_pos], assumption+)
lemmas fraction_in=ktr[OF fraction_pos]
lemma fraction_law:
  assumes m: "m\<in>nat" and n: "n\<in>nat"
  shows "whole(succ(n))*\<^sub>kfraction(m,n)=whole(succ(m))"
  unfolding fraction_def by (rule kq_times[OF ktr[OF whole_pos[OF m]] whole_pos[OF n]])

lemma stretch:
  assumes u: "z0<\<^sub>ka"
  shows "\<exists>n\<in>nat. u1<\<^sub>kwhole(succ(n))*\<^sub>ka"
proof -
  obtain i where i: "i\<in>nat" and v: "u1<\<^sub>kwhole(i)*\<^sub>ka" using archimedean[OF u k1] by blast
  show ?thesis by (rule bexI[where x=i], subst whole_step[OF i ktr[OF u]],
      rule kt_trans[OF v kt_add_pos[OF ktr[OF v] u]], rule i)
qed

theorem fraction_between:
  assumes x: "z0\<le>\<^sub>kx" and h: "x<\<^sub>ky"
  shows "\<exists>m\<in>nat. \<exists>n\<in>nat. x<\<^sub>kfraction(m,n) \<and> fraction(m,n)<\<^sub>ky"
proof -
  obtain n where n: "n\<in>nat" and v: "u1<\<^sub>kwhole(succ(n))*\<^sub>k(y-\<^sub>kx)" using stretch[OF kt_to_pos[OF h]] by blast
  let ?N="whole(succ(n))"
  let ?L="?N*\<^sub>kx" and ?U="?N*\<^sub>ky"
  note p=whole_pos[OF n] and k=ktr[OF p] and a=kr[OF x] and b=ktr[OF h]
  note l=kmul[OF k a] and u=kmul[OF k b]
  have y: "u1<\<^sub>k?U-\<^sub>k?L" using v by (simp only: km_sub[OF k b a])
  have gap: "?L+\<^sub>ku1<\<^sub>k?U" using kt_add[OF y l] by (simp only: ka_sym[OF k1 l] ka_restore[OF u l])
  obtain j where j: "j\<in>nat" and bnd: "?L<\<^sub>kwhole(j)" using whole_above[OF l] by blast
  obtain m where m: "m\<in>nat" and f: "whole(m)\<le>\<^sub>k?L" and g: "?L<\<^sub>kwhole(succ(m))"
    using whole_above_step[OF kr_product[OF kt_le[OF p] x] j bnd] by blast
  have t: "whole(succ(m))<\<^sub>k?U" by (subst wholeS[OF m], rule kr_kt[OF kr_add[OF f k1] gap])
  note q=fraction_in[OF m n]
  show ?thesis by (rule bexI[where x=m], rule bexI[where x=n], rule conjI,
      rule kt_mul_cancel[OF a q p], subst fraction_law[OF m n], rule g,
      rule kt_mul_cancel[OF q b p], subst fraction_law[OF m n], rule t, rule n, rule m)
qed

definition positive_bits :: "i\<Rightarrow>i" where
  "positive_bits(x) \<equiv> {p\<in>nat\<times>nat. fraction(fst(p),snd(p))<\<^sub>kx}"

lemma bit_iff:
  "\<lbrakk>m\<in>nat; n\<in>nat\<rbrakk> \<Longrightarrow> (\<langle>m,n\<rangle>\<in>positive_bits(x) \<longleftrightarrow> fraction(m,n)<\<^sub>kx)"
  unfolding positive_bits_def by simp

lemma bit_pos:
  assumes t: "p\<in>positive_bits(x)"
  shows "z0<\<^sub>kx"
proof -
  have p: "p\<in>nat\<times>nat" and h: "fraction(fst(p),snd(p))<\<^sub>kx" using t unfolding positive_bits_def by blast+
  show ?thesis by (rule kt_trans[OF fraction_pos[OF fst_type[OF p] snd_type[OF p]] h])
qed

lemma bits_empty: "positive_bits(z0)=0" by (rule equals0I, drule bit_pos, simp)

lemma bits_separate:
  assumes h: "x<\<^sub>ky" and p: "z0<\<^sub>ky"
  shows "positive_bits(x)\<noteq>positive_bits(y)"
proof -
  have b: "\<exists>m\<in>nat. \<exists>n\<in>nat. \<not>fraction(m,n)<\<^sub>kx \<and> fraction(m,n)<\<^sub>ky"
  proof (cases "z0\<le>\<^sub>kx")
    case True
    obtain m n where m: "m\<in>nat" and n: "n\<in>nat" and a: "x<\<^sub>kfraction(m,n)" and b: "fraction(m,n)<\<^sub>ky"
      using fraction_between[OF True h] by blast
    have z: "\<not>fraction(m,n)<\<^sub>kx" by (rule notI, drule kt_le, erule notE[OF kt_noteq[OF a]])
    show ?thesis by (rule bexI[where x=m], rule bexI[where x=n], rule conjI[OF z b], rule n, rule m)
  next
    case False
    obtain m n where m: "m\<in>nat" and n: "n\<in>nat" and a: "z0<\<^sub>kfraction(m,n)" and b: "fraction(m,n)<\<^sub>ky"
      using fraction_between[OF kr_refl[OF k0] p] by blast
    have z: "\<not>fraction(m,n)<\<^sub>kx" by (rule notI, rule notE[OF False], rule kt_le, rule kt_trans[OF a], assumption)
    show ?thesis by (rule bexI[where x=m], rule bexI[where x=n], rule conjI[OF z b], rule n, rule m)
  qed
  obtain m n where m: "m\<in>nat" and n: "n\<in>nat" and a: "\<not> fraction(m,n)<\<^sub>kx" and t: "fraction(m,n)<\<^sub>ky" using b by blast
  show ?thesis using a t bit_iff[OF m n, of x] bit_iff[OF m n, of y] by auto
qed

end

end
