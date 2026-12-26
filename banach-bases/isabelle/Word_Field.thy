theory Word_Field
 imports Finite_Tally
begin


section \<open>A field with no assumed ordering of its underlying set\<close>

locale word_field =
  fixes K z0 u1 :: i
    and plusK :: "[i,i]\<Rightarrow>i" (infixl \<open>+\<^sub>k\<close> 65)
    and multK :: "[i,i]\<Rightarrow>i" (infixl \<open>*\<^sub>k\<close> 70)
    and negK :: "i\<Rightarrow>i"
  assumes k0 [simp]: "z0\<in>K"
    and k1 [simp]: "u1\<in>K"
    and k10 [simp]: "u1\<noteq>z0"
    and kadd [simp]: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> a+\<^sub>kb\<in>K"
    and kmul [simp]: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> a*\<^sub>kb\<in>K"
    and kneg [simp]: "a\<in>K \<Longrightarrow> negK(a)\<in>K"
    and ka_zero [simp]: "a\<in>K \<Longrightarrow> a+\<^sub>kz0=a"
    and ka_sym: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> a+\<^sub>kb=b+\<^sub>ka"
    and ka_assoc: "\<lbrakk>a\<in>K; b\<in>K; c\<in>K\<rbrakk> \<Longrightarrow> (a+\<^sub>kb)+\<^sub>kc=a+\<^sub>k(b+\<^sub>kc)"
    and ka_inv [simp]: "a\<in>K \<Longrightarrow> a+\<^sub>knegK(a)=z0"
    and km_one [simp]: "a\<in>K \<Longrightarrow> a*\<^sub>ku1=a"
    and km_sym: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> a*\<^sub>kb=b*\<^sub>ka"
    and km_assoc: "\<lbrakk>a\<in>K; b\<in>K; c\<in>K\<rbrakk> \<Longrightarrow> (a*\<^sub>kb)*\<^sub>kc=a*\<^sub>k(b*\<^sub>kc)"
    and km_inv: "\<lbrakk>a\<in>K; a\<noteq>z0\<rbrakk> \<Longrightarrow> \<exists>b\<in>K. a*\<^sub>kb=u1"
    and km_dist: "\<lbrakk>a\<in>K; b\<in>K; c\<in>K\<rbrakk> \<Longrightarrow> a*\<^sub>k(b+\<^sub>kc)=a*\<^sub>kb+\<^sub>ka*\<^sub>kc"
begin

definition subK :: "[i,i]\<Rightarrow>i" (infixl \<open>-\<^sub>k\<close> 65) where
  "a-\<^sub>kb \<equiv> a+\<^sub>knegK(b)"

lemma ksub [simp]: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> a-\<^sub>kb\<in>K"
  unfolding subK_def by simp

lemma ka_0 [simp]: "a\<in>K \<Longrightarrow> z0+\<^sub>ka=a"
  by (subst ka_sym, simp_all)

lemma ka_inv0 [simp]: "a\<in>K \<Longrightarrow> negK(a)+\<^sub>ka=z0"
  by (subst ka_sym, simp_all)

lemma ka_restore [simp]: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> (a-\<^sub>kb)+\<^sub>kb=a"
  unfolding subK_def by (subst ka_assoc, simp_all)

lemma ka_cancel [simp]: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> (a+\<^sub>kb)-\<^sub>kb=a"
  unfolding subK_def by (subst ka_assoc, simp_all)

end

context word_field
begin

lemma k0n [simp]: "negK(z0)=z0"
  using ka_inv[OF k0] by (simp only: ka_0[OF kneg[OF k0]])

lemma ks_0 [simp]: "a\<in>K \<Longrightarrow> a-\<^sub>kz0=a" unfolding subK_def by simp
lemma ks_self [simp]: "a\<in>K \<Longrightarrow> a-\<^sub>ka=z0" unfolding subK_def by simp
lemma k0s [simp]: "a\<in>K \<Longrightarrow> z0-\<^sub>ka=negK(a)" unfolding subK_def by simp

lemma ka_right: "\<lbrakk>a\<in>K; b\<in>K; c\<in>K; a+\<^sub>kc=b+\<^sub>kc\<rbrakk> \<Longrightarrow> a=b"
proof -
  assume a: "a\<in>K" and b: "b\<in>K" and c: "c\<in>K" and eq: "a+\<^sub>kc=b+\<^sub>kc"
  have "a=(a+\<^sub>kc)-\<^sub>kc" by (simp add: a c)
  also have "...=b" by (simp only: eq ka_cancel[OF b c])
  finally show "a=b" .
qed

lemma ka_left: "\<lbrakk>a\<in>K; b\<in>K; c\<in>K; c+\<^sub>ka=c+\<^sub>kb\<rbrakk> \<Longrightarrow> a=b"
  by (rule ka_right[where c=c], assumption+, subst ka_sym, assumption+, subst ka_sym[of b], assumption+)

lemma ks_eq [simp]: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> (a-\<^sub>kb=z0 \<longleftrightarrow> a=b)"
  unfolding subK_def by (auto intro: ka_right[where c="negK(b)"])

lemma kn_inv [simp]: "a\<in>K \<Longrightarrow> negK(negK(a))=a"
  by (rule ka_right[where c="negK(a)"], simp_all)

lemma k_restore_left [simp]: "\<lbrakk>x\<in>K; y\<in>K\<rbrakk> \<Longrightarrow> y+\<^sub>k(x-\<^sub>ky)=x"
  by (subst ka_sym, simp_all)

lemma k_sub_flip [simp]: "\<lbrakk>x\<in>K; y\<in>K\<rbrakk> \<Longrightarrow> x-\<^sub>k(x-\<^sub>ky)=y"
  by (rule ka_right[where c="x-\<^sub>ky"], simp_all)

lemma ka_lcomm: "\<lbrakk>a\<in>K; b\<in>K; c\<in>K\<rbrakk> \<Longrightarrow> a+\<^sub>k(b+\<^sub>kc)=b+\<^sub>k(a+\<^sub>kc)"
  by (subst ka_assoc[symmetric], assumption+, subst ka_sym[of a b], assumption+, rule ka_assoc, assumption+)

lemmas ka_ac = ka_assoc ka_lcomm ka_sym

lemma ka_rearrange:
  "\<lbrakk>a\<in>K; b\<in>K; c\<in>K; d\<in>K\<rbrakk> \<Longrightarrow> (a+\<^sub>kb)+\<^sub>k(c+\<^sub>kd)=(a+\<^sub>kc)+\<^sub>k(b+\<^sub>kd)"
  by (simp add: ka_ac)

lemma kn_sum: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> negK(a+\<^sub>kb)=negK(a)+\<^sub>knegK(b)"
  by (rule ka_right[where c="a+\<^sub>kb"], simp, simp, simp, subst ka_rearrange, simp_all)

lemma ks_exchange:
  "\<lbrakk>a\<in>K; b\<in>K; c\<in>K; d\<in>K\<rbrakk> \<Longrightarrow> (a-\<^sub>kb)-\<^sub>k(c-\<^sub>kd)=(a-\<^sub>kc)-\<^sub>k(b-\<^sub>kd)"
  unfolding subK_def by (simp add: kn_sum ka_ac)

lemma ks_sub [simp]:
  "\<lbrakk>a\<in>K; b\<in>K; c\<in>K\<rbrakk> \<Longrightarrow> (a-\<^sub>kc)-\<^sub>k(b-\<^sub>kc)=a-\<^sub>kb"
  by (subst ks_exchange, simp_all)

lemma ks_move:
  "\<lbrakk>a\<in>K; b\<in>K; c\<in>K; d\<in>K; a-\<^sub>kb=c-\<^sub>kd\<rbrakk> \<Longrightarrow> a-\<^sub>kc=b-\<^sub>kd"
  by (subst ks_eq[symmetric], simp, simp, subst ks_exchange, assumption+, simp)

lemma ks_add:
  "\<lbrakk>a\<in>K; b\<in>K; c\<in>K; d\<in>K\<rbrakk> \<Longrightarrow> (a+\<^sub>kb)-\<^sub>k(c+\<^sub>kd)=(a-\<^sub>kc)+\<^sub>k(b-\<^sub>kd)"
  unfolding subK_def by (simp add: kn_sum ka_ac)

lemma km_1 [simp]: "a\<in>K \<Longrightarrow> u1*\<^sub>ka=a" by (subst km_sym, simp_all)
lemma km_zero [simp]: "a\<in>K \<Longrightarrow> a*\<^sub>kz0=z0"
proof -
  assume a: "a\<in>K"
  have e: "a*\<^sub>k(z0+\<^sub>kz0)=a*\<^sub>kz0+\<^sub>ka*\<^sub>kz0" by (rule km_dist, simp_all add: a)
  show ?thesis by (rule ka_right[where c="a*\<^sub>kz0"], simp_all add: a, use e a in auto)
qed
lemma km_0 [simp]: "a\<in>K \<Longrightarrow> z0*\<^sub>ka=z0" by (subst km_sym, simp_all)

lemma km_negative:
  "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> a*\<^sub>knegK(b)=negK(a*\<^sub>kb)"
  by (rule ka_right[where c="a*\<^sub>kb"], simp, simp, simp, subst km_dist[symmetric], simp_all)

lemma km_sub:
  "\<lbrakk>a\<in>K; b\<in>K; c\<in>K\<rbrakk> \<Longrightarrow> a*\<^sub>k(b-\<^sub>kc)=a*\<^sub>kb-\<^sub>ka*\<^sub>kc"
  unfolding subK_def by (simp add: km_dist km_negative)

lemma km_solve:
  assumes h: "a\<in>K" and n: "a\<noteq>z0" and k: "b\<in>K"
  shows "\<exists>c\<in>K. c*\<^sub>ka=b"
proof -
  obtain v where v: "v\<in>K" and i: "a*\<^sub>kv=u1" using km_inv[OF h n] by blast
  show ?thesis by (rule bexI[where x="b*\<^sub>kv"], simp only: km_assoc[OF k v h] km_sym[OF v h] i km_one[OF k],
       rule kmul[OF k v])
qed

lemma km_neg_left:
  "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> negK(a)*\<^sub>kb=negK(a*\<^sub>kb)"
  by (subst km_sym, simp, simp, subst km_negative, simp, simp, subst km_sym, simp_all)
lemma km_dist_r:
  "\<lbrakk>a\<in>K; b\<in>K; c\<in>K\<rbrakk> \<Longrightarrow> (a+\<^sub>kb)*\<^sub>kc=a*\<^sub>kc+\<^sub>kb*\<^sub>kc"
  by (subst km_sym, simp, simp, subst km_dist, simp, simp, simp, simp add: km_sym)
lemma km_sub_r:
  "\<lbrakk>a\<in>K; b\<in>K; c\<in>K\<rbrakk> \<Longrightarrow> (a-\<^sub>kb)*\<^sub>kc=a*\<^sub>kc-\<^sub>kb*\<^sub>kc"
  by (subst km_sym, simp, simp, subst km_sub, simp, simp, simp, simp add: km_sym)

lemma km_cancel:
  assumes a: "a\<in>K" and b: "b\<in>K" and c: "c\<in>K" and n: "c\<noteq>z0" and h: "c*\<^sub>ka=c*\<^sub>kb"
  shows "a=b"
proof -
  obtain d where d: "d\<in>K" and u: "c*\<^sub>kd=u1" using km_inv[OF c n] by blast
  have "d*\<^sub>k(c*\<^sub>ka)=d*\<^sub>k(c*\<^sub>kb)" by (simp only: h)
  thus ?thesis by (simp only: km_assoc[OF d c a,symmetric] km_assoc[OF d c b,symmetric]
    km_sym[OF d c] u km_1[OF a] km_1[OF b])
qed

end

end
