theory Magnitude
 imports Order_Arithmetic
begin

context ordered_coefficients
begin
section \<open>Absolute value and error bounds\<close>

definition mag :: "i\<Rightarrow>i" where
  "mag(a) \<equiv> (if z0\<le>\<^sub>ka then a else negK(a))"

lemma mag_pos: "z0\<le>\<^sub>ka \<Longrightarrow> mag(a)=a" unfolding mag_def by simp
lemma mag_neg:
  assumes h: "a\<le>\<^sub>kz0"
  shows "mag(a)=negK(a)"
proof (cases "z0\<le>\<^sub>ka")
  case True
  have e: "a=z0" by (rule kr_anti[OF h True])
  show ?thesis by (subst mag_pos[OF True], simp add: e)
next
  case False
  show ?thesis by (simp add: mag_def False)
qed

lemma mag_in [simp]: "a\<in>K \<Longrightarrow> mag(a)\<in>K" unfolding mag_def by auto
lemma mag_0 [simp]: "mag(z0)=z0" by (rule mag_pos, simp)
lemma mag_1 [simp]: "mag(u1)=u1" by (rule mag_pos[OF kr_one])
lemma mag_nonneg [simp]:
  assumes a: "a\<in>K"
  shows "z0\<le>\<^sub>kmag(a)" by (rule disjE[OF kr_total[OF k0 a]], subst mag_pos, assumption+, subst mag_neg, assumption, rule kr_neg_zero, assumption)
lemma mag_flip [simp]:
  assumes a: "a\<in>K"
  shows "mag(negK(a))=mag(a)"
proof (cases "z0\<le>\<^sub>ka")
  case True
  show ?thesis by (simp only: mag_neg[OF kr_zero_neg[OF True]] mag_pos[OF True] kn_inv[OF a])
next
  case False
  note n=kt_le[OF kt_not[OF k0 a False]]
  show ?thesis by (simp only: mag_neg[OF n] mag_pos[OF kr_neg_zero[OF n]])
qed

lemma mag_self:
  assumes a: "a\<in>K"
  shows "a\<le>\<^sub>kmag(a)" by (rule disjE[OF kr_total[OF k0 a]], subst mag_pos, assumption, rule kr_refl[OF a], rule kr_trans, assumption, rule mag_nonneg[OF a])
lemma mag_opposite:
  assumes a: "a\<in>K"
  shows "negK(a)\<le>\<^sub>kmag(a)" using mag_self[OF kneg[OF a]] by (simp only: mag_flip[OF a])
lemma mag_le:
  assumes h: "a\<le>\<^sub>kb" and t: "negK(a)\<le>\<^sub>kb"
  shows "mag(a)\<le>\<^sub>kb" unfolding mag_def using h t by auto
lemma mag_vanish [simp]:
  assumes a: "a\<in>K"
  shows "mag(a)=z0 \<longleftrightarrow> a=z0"
proof
  assume e: "mag(a)=z0"
  have h: "a\<le>\<^sub>kz0" using mag_self[OF a] by (simp only: e)
  have t: "z0\<le>\<^sub>ka" using kr_neg[OF mag_opposite[OF a]] by (simp only: e k0n kn_inv[OF a])
  show "a=z0" by (rule kr_anti[OF h t])
next
  assume "a=z0" then show "mag(a)=z0" by simp
qed
lemma mag_gt:
  assumes a: "a\<in>K" and n: "a\<noteq>z0"
  shows "z0<\<^sub>kmag(a)" by (rule ktI[OF mag_nonneg[OF a]], rule notI, rule notE[OF n], rule iffD1[OF mag_vanish[OF a]], rule sym, assumption)

lemma mag_triangle:
  assumes a: "a\<in>K" and b: "b\<in>K"
  shows "mag(a+\<^sub>kb)\<le>\<^sub>kmag(a)+\<^sub>kmag(b)"
  by (rule mag_le[OF kr_plus[OF mag_self[OF a] mag_self[OF b]]],
      subst kn_sum[OF a b], rule kr_plus[OF mag_opposite[OF a] mag_opposite[OF b]])

lemma mag_sub:
  assumes a: "a\<in>K" and b: "b\<in>K"
  shows "mag(a-\<^sub>kb)\<le>\<^sub>kmag(a)+\<^sub>kmag(b)"
  using mag_triangle[OF a kneg[OF b]] by (simp only: subK_def mag_flip[OF b])
lemma mag_sym:
  assumes a: "a\<in>K" and b: "b\<in>K"
  shows "mag(a-\<^sub>kb)=mag(b-\<^sub>ka)"
  by (subst mag_flip[OF ksub[OF a b],symmetric], subst kn_diff[OF a b], rule refl)

lemma mag_prod_pos:
  assumes a: "z0\<le>\<^sub>ka" and b: "b\<in>K"
  shows "mag(a*\<^sub>kb)=a*\<^sub>kmag(b)"
proof (cases "z0\<le>\<^sub>kb")
  case True
  show ?thesis by (simp only: mag_pos[OF kr_product[OF a True]] mag_pos[OF True])
next
  case False
  note n=kt_le[OF kt_not[OF k0 b False]]
  have h: "a*\<^sub>kb\<le>\<^sub>kz0" using kr_mul[OF a n] by (simp add: kr[OF a])
  show ?thesis by (simp only: mag_neg[OF h] mag_neg[OF n] km_negative[OF kr[OF a] b])
qed

lemma mag_prod:
  assumes a: "a\<in>K" and b: "b\<in>K"
  shows "mag(a*\<^sub>kb)=mag(a)*\<^sub>kmag(b)"
proof (cases "z0\<le>\<^sub>ka")
  case True
  show ?thesis by (simp only: mag_pos[OF True] mag_prod_pos[OF True b])
next
  case False
  note h=kt_le[OF kt_not[OF k0 a False]]
  show ?thesis using mag_prod_pos[OF kr_neg_zero[OF h] b]
    by (simp only: km_neg_left[OF a b] mag_flip[OF kmul[OF a b]] mag_neg[OF h])
qed

lemma mag_chain:
  assumes x: "x\<in>K" and y: "y\<in>K" and z: "z\<in>K"
  shows "mag(x-\<^sub>kz)\<le>\<^sub>kmag(x-\<^sub>ky)+\<^sub>kmag(y-\<^sub>kz)"
proof -
  have e: "(x-\<^sub>ky)+\<^sub>k(y-\<^sub>kz)=x-\<^sub>kz" unfolding subK_def
    by (simp only: ka_assoc[OF x kneg[OF y] kadd[OF y kneg[OF z]]]
        ka_assoc[OF kneg[OF y] y kneg[OF z], symmetric] ka_inv0[OF y] ka_0[OF kneg[OF z]])
  show ?thesis using mag_triangle[OF ksub[OF x y] ksub[OF y z]] by (simp only: e)
qed



lemma mag_approx:
  assumes x: "x\<in>K" and y: "y\<in>K" and a: "mag(x-\<^sub>ky)\<le>\<^sub>k\<epsilon>"
  shows "x\<le>\<^sub>ky+\<^sub>k\<epsilon>"
  by (subst ka_sym[OF y kr[OF a]], rule kr_minus_left[OF x y kr_trans[OF mag_self[OF ksub[OF x y]] a]])

lemma mag_left:
  assumes x: "x\<in>K" and y: "y\<in>K" and a: "mag(x-\<^sub>ky)\<le>\<^sub>k\<epsilon>"
  shows "x-\<^sub>k\<epsilon>\<le>\<^sub>ky"
  by (rule kr_minus_le[OF y kr[OF a] mag_approx[OF x y a]])

lemma mag_box:
  assumes x: "x\<in>K" and y: "y\<in>K" and e: "\<epsilon>\<in>K" and a: "x-\<^sub>k\<epsilon>\<le>\<^sub>ky" and b: "y\<le>\<^sub>kx+\<^sub>k\<epsilon>"
  shows "mag(x-\<^sub>ky)\<le>\<^sub>k\<epsilon>"
proof -
  have h: "x\<le>\<^sub>k\<epsilon>+\<^sub>ky" by (subst ka_sym[OF e y], rule kr_minus_left[OF x e a])
  have k: "y\<le>\<^sub>k\<epsilon>+\<^sub>kx" by (subst ka_sym[OF e x], rule b)
  show ?thesis by (rule mag_le[OF kr_minus_le[OF e y h]], subst kn_diff[OF x y], rule kr_minus_le[OF e x k])
qed

lemma mag_near:
  assumes x: "x\<in>K" and y: "y\<in>K" and a: "mag(x-\<^sub>ky)\<le>\<^sub>k\<epsilon>" and b: "mag(y)\<le>\<^sub>k\<delta>"
  shows "mag(x)\<le>\<^sub>k\<delta>+\<^sub>k\<epsilon>"
proof -
  have h: "mag(x)\<le>\<^sub>kmag(y)+\<^sub>kmag(x-\<^sub>ky)"
    using mag_triangle[OF y ksub[OF x y]] by (simp only: k_restore_left[OF x y])
  show ?thesis by (rule kr_trans[OF h kr_plus[OF b a]])
qed

lemma mag_both:
  assumes x: "x\<in>K" and y: "y\<in>K" and z: "z\<in>K" and e: "mag(x-\<^sub>ky)\<le>\<^sub>k\<epsilon>" and d: "mag(y-\<^sub>kz)\<le>\<^sub>k\<delta>"
  shows "mag(x-\<^sub>kz)\<le>\<^sub>k\<epsilon>+\<^sub>k\<delta>"
  by (rule kr_trans[OF mag_chain[OF x y z] kr_plus[OF e d]])

lemma mag_close:
  assumes a: "x\<in>K" and b: "y\<in>K" and h: "\<And>\<epsilon>. z0<\<^sub>k\<epsilon> \<Longrightarrow> mag(x-\<^sub>ky)\<le>\<^sub>k\<epsilon>"
  shows "x=y"
proof -
  note t=ksub[OF a b]
  have le: "mag(x-\<^sub>ky)\<le>\<^sub>kz0"
    by (rule positive_tolerance[OF mag_in[OF t] k0], subst ka_0, rule ktr, assumption, rule h, assumption)
  show ?thesis by (rule iffD1[OF ks_eq[OF a b]], rule iffD1[OF mag_vanish[OF t]],
       rule kr_anti[OF le mag_nonneg[OF t]])
qed

end

end
