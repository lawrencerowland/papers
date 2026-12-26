theory Order_Arithmetic
 imports Scalar_Order
begin

context ordered_coefficients
begin
section \<open>Inequalities and positive scaling\<close>

lemma kn_diff: "\<lbrakk>x\<in>K; y\<in>K\<rbrakk> \<Longrightarrow> negK(x-\<^sub>ky)=y-\<^sub>kx"
  unfolding subK_def by (simp add: kn_sum ka_sym)

lemma kr_diff:
  assumes x: "x\<le>\<^sub>ky" and u: "u\<le>\<^sub>kv"
  shows "x-\<^sub>kv \<le>\<^sub>k y-\<^sub>ku"
  unfolding subK_def by (rule kr_plus[OF x kr_neg[OF u]])

lemma kr_to_pos: "a\<le>\<^sub>kb \<Longrightarrow> z0\<le>\<^sub>kb-\<^sub>ka"
  by (frule kl, drule kr_add[OF _ kneg], assumption, simp add: subK_def)
lemma kt_to_pos: "a<\<^sub>kb \<Longrightarrow> z0<\<^sub>kb-\<^sub>ka"
  by (frule ktl, drule kt_add[OF _ kneg], assumption, simp add: subK_def)
lemma kr_of_pos:
  assumes a: "a\<in>K" and b: "b\<in>K" and e: "z0\<le>\<^sub>kb-\<^sub>ka"
  shows "a\<le>\<^sub>kb" using kr_add[OF e a] by (simp add: a b)
lemma kt_of_pos:
  assumes a: "a\<in>K" and b: "b\<in>K" and e: "z0<\<^sub>kb-\<^sub>ka"
  shows "a<\<^sub>kb" using kt_add[OF e a] by (simp add: a b)

lemma kr_minus_right:
  assumes x: "x\<in>K" and y: "y\<in>K" and t: "a\<le>\<^sub>kx-\<^sub>ky"
  shows "a+\<^sub>ky\<le>\<^sub>kx"
  using kr_add[OF t y] by (simp add: x y)
lemma kr_minus_left:
  assumes x: "x\<in>K" and y: "y\<in>K" and t: "x-\<^sub>ky\<le>\<^sub>ka"
  shows "x\<le>\<^sub>ka+\<^sub>ky"
  using kr_add[OF t y] by (simp add: x y)
lemma kr_le_minus:
  assumes x: "x\<in>K" and y: "y\<in>K" and t: "x+\<^sub>ky\<le>\<^sub>ka"
  shows "x\<le>\<^sub>ka-\<^sub>ky"
  by (rule kr_cancel_add[OF x ksub[OF kr[OF t] y] y], simp only: ka_restore[OF kr[OF t] y] t)
lemma kr_minus_le:
  assumes x: "x\<in>K" and y: "y\<in>K" and t: "a\<le>\<^sub>kx+\<^sub>ky"
  shows "a-\<^sub>ky\<le>\<^sub>kx"
  by (rule kr_cancel_add[OF ksub[OF kl[OF t] y] x y], simp only: ka_restore[OF kl[OF t] y] t)

lemma kr_mul:
  assumes c: "z0\<le>\<^sub>kc" and h: "a\<le>\<^sub>kb"
  shows "c*\<^sub>ka\<le>\<^sub>kc*\<^sub>kb"
  by (rule kr_of_pos[OF kmul[OF kr[OF c] kl[OF h]] kmul[OF kr[OF c] kr[OF h]]],
      subst km_sub[OF kr[OF c] kr[OF h] kl[OF h],symmetric], rule kr_product[OF c kr_to_pos[OF h]])

lemma kr_mul_r:
  assumes h: "a\<le>\<^sub>kb" and c: "z0\<le>\<^sub>kc"
  shows "a*\<^sub>kc\<le>\<^sub>kb*\<^sub>kc"
  by (subst km_sym[OF kl[OF h] kr[OF c]], subst km_sym[OF kr[OF h] kr[OF c]], rule kr_mul[OF c h])

lemma kt_mul:
  assumes c: "z0<\<^sub>kc" and h: "a<\<^sub>kb"
  shows "c*\<^sub>ka<\<^sub>kc*\<^sub>kb"
  by (rule ktI[OF kr_mul[OF kt_le[OF c] kt_le[OF h]]], rule notI, rule notE[OF kt_ne[OF h]],
      rule km_cancel[OF ktl[OF h] ktr[OF h] ktr[OF c]], use kt_ne[OF c] in blast, assumption)

lemma kt_mul_r:
  assumes h: "a<\<^sub>kb" and c: "z0<\<^sub>kc"
  shows "a*\<^sub>kc<\<^sub>kb*\<^sub>kc"
  by (subst km_sym[OF ktl[OF h] ktr[OF c]], subst km_sym[OF ktr[OF h] ktr[OF c]], rule kt_mul[OF c h])

lemma kt_product:
  assumes a: "z0<\<^sub>ka" and b: "z0<\<^sub>kb"
  shows "z0<\<^sub>ka*\<^sub>kb"
  using kt_mul[OF a b] by (simp only: km_zero[OF ktr[OF a]])



lemma kr_mul_cancel:
  assumes a: "a\<in>K" and b: "b\<in>K" and c: "z0<\<^sub>kc" and t: "c*\<^sub>ka\<le>\<^sub>kc*\<^sub>kb"
  shows "a\<le>\<^sub>kb" by (rule kr_not[OF b a], rule notI, rule notE[OF _ t], rule kt_noteq, rule kt_mul[OF c], assumption)

lemma kt_mul_cancel:
  assumes a: "a\<in>K" and b: "b\<in>K" and c: "z0<\<^sub>kc" and t: "c*\<^sub>ka<\<^sub>kc*\<^sub>kb"
  shows "a<\<^sub>kb" by (rule kt_not[OF b a], rule notI, rule notE[OF kt_noteq[OF t]], rule kr_mul[OF kt_le[OF c]], assumption)

definition quotientK :: "[i,i]\<Rightarrow>i" where
  "quotientK(x,c) \<equiv> THE y. y\<in>K \<and> c*\<^sub>ky=x"

lemma quotientK_law:
  assumes x: "x\<in>K" and c: "z0<\<^sub>kc"
  shows "quotientK(x,c)\<in>K \<and> c*\<^sub>kquotientK(x,c)=x"
proof -
  note t=ktr[OF c]
  have n: "c\<noteq>z0" using kt_ne[OF c] by blast
  obtain v where v: "v\<in>K" and d: "v*\<^sub>kc=x" using km_solve[OF t n x] by blast
  have e: "c*\<^sub>kv=x" by (subst km_sym[OF t v], rule d)
  have u: "\<exists>!y. y\<in>K \<and> c*\<^sub>ky=x" by (rule ex1I[where a=v], rule conjI[OF v e],
    erule conjE, rule km_cancel[OF _ v t n], assumption, use e in auto)
  show ?thesis unfolding quotientK_def by (rule theI[OF u])
qed

lemmas kq_in=conjunct1[OF quotientK_law]
lemmas kq_times=conjunct2[OF quotientK_law]

lemma kq_pos:
  assumes x: "z0<\<^sub>kx" and c: "z0<\<^sub>kc"
  shows "z0<\<^sub>kquotientK(x,c)"
  by (rule kt_mul_cancel[OF k0 kq_in[OF ktr[OF x] c] c],
      simp only: kq_times[OF ktr[OF x] c] km_zero[OF ktr[OF c]] x)

lemma kt_double:
  assumes x: "z0<\<^sub>kx"
  shows "x<\<^sub>kx+\<^sub>kx" by (rule kt_add_pos[OF ktr[OF x] x])

lemma halve:
  assumes x: "z0<\<^sub>kx"
  shows "\<exists>y. z0<\<^sub>ky \<and> y+\<^sub>ky=x"
proof -
  have t: "z0<\<^sub>ku1+\<^sub>ku1" by (rule kt_trans[OF kt_one kt_double[OF kt_one]])
  note q=kq_in[OF ktr[OF x] t]
  show ?thesis by (rule exI[where x="quotientK(x,u1+\<^sub>ku1)"], rule conjI[OF kq_pos[OF x t]],
       use kq_times[OF ktr[OF x] t] in \<open>simp only: km_dist_r[OF k1 k1 q] km_1[OF q]\<close>)
qed

lemma positive_tolerance:
  assumes x: "a\<in>K" and y: "b\<in>K" and d: "\<And>\<epsilon>. z0<\<^sub>k\<epsilon> \<Longrightarrow> a\<le>\<^sub>kb+\<^sub>k\<epsilon>"
  shows "a\<le>\<^sub>kb"
proof (rule kr_not[OF y x], rule notI)
  assume h: "b<\<^sub>ka"
  obtain u where p: "z0<\<^sub>ku" and eq: "u+\<^sub>ku=a-\<^sub>kb" using halve[OF kt_to_pos[OF h]] by blast
  note u=ktr[OF p]
  have e: "a-\<^sub>kb\<le>\<^sub>ku" by (rule kr_minus_le[OF u y], subst ka_sym[OF u y], rule d[OF p])
  have "u<\<^sub>ka-\<^sub>kb" by (subst eq[symmetric], rule kt_double[OF p])
  thus False by (rule notE[OF kt_noteq e])
qed

end

end
