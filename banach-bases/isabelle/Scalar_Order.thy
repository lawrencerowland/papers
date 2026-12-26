theory Scalar_Order
 imports Word_Field
begin

section \<open>A totally ordered field\<close>

locale ordered_coefficients = word_field +
  fixes leK :: "[i,i]\<Rightarrow>o" (infixl \<open>\<le>\<^sub>k\<close> 50)
  assumes kr_type: "a\<le>\<^sub>kb \<Longrightarrow> a\<in>K \<and> b\<in>K"
    and kr_refl [simp]: "a\<in>K \<Longrightarrow> a\<le>\<^sub>ka"
    and kr_trans: "\<lbrakk>a\<le>\<^sub>kb; b\<le>\<^sub>kc\<rbrakk> \<Longrightarrow> a\<le>\<^sub>kc"
    and kr_anti: "\<lbrakk>a\<le>\<^sub>kb; b\<le>\<^sub>ka\<rbrakk> \<Longrightarrow> a=b"
    and kr_total: "\<lbrakk>a\<in>K; b\<in>K\<rbrakk> \<Longrightarrow> a\<le>\<^sub>kb \<or> b\<le>\<^sub>ka"
    and kr_add: "\<lbrakk>a\<le>\<^sub>kb; c\<in>K\<rbrakk> \<Longrightarrow> a+\<^sub>kc \<le>\<^sub>k b+\<^sub>kc"
    and kr_product: "\<lbrakk>z0\<le>\<^sub>ka; z0\<le>\<^sub>kb\<rbrakk> \<Longrightarrow> z0 \<le>\<^sub>k a*\<^sub>kb"
    and kr_one [simp]: "z0\<le>\<^sub>ku1"
begin

definition lessK :: "[i,i]\<Rightarrow>o" (infixl \<open><\<^sub>k\<close> 50) where
  "a<\<^sub>kb \<equiv> (a\<le>\<^sub>kb \<and> a\<noteq>b)"

lemmas kl=conjunct1[OF kr_type]
lemmas kr=conjunct2[OF kr_type]
lemma kt_le: "a<\<^sub>kb \<Longrightarrow> a\<le>\<^sub>kb" unfolding lessK_def by blast
lemma kt_ne: "a<\<^sub>kb \<Longrightarrow> a\<noteq>b" unfolding lessK_def by blast
lemmas ktl=kl[OF kt_le]
lemmas ktr=kr[OF kt_le]
lemma ktI: "\<lbrakk>a\<le>\<^sub>kb; a\<noteq>b\<rbrakk> \<Longrightarrow> a<\<^sub>kb" unfolding lessK_def by blast
lemma kt_irrefl [simp]: "\<not> a<\<^sub>ka" unfolding lessK_def by simp
lemma kt_one [simp]: "z0<\<^sub>ku1" by (rule ktI[OF kr_one], rule notI, rule notE[OF k10], rule sym, assumption)
lemma kt_noteq: "a<\<^sub>kb \<Longrightarrow> \<not>b\<le>\<^sub>ka" unfolding lessK_def using kr_anti by blast
lemma kt_not: "\<lbrakk>a\<in>K; b\<in>K; \<not>a\<le>\<^sub>kb\<rbrakk> \<Longrightarrow> b<\<^sub>ka" unfolding lessK_def
  by (rule conjI, blast dest: kr_total, auto)
lemma kr_not: "\<lbrakk>a\<in>K; b\<in>K; \<not>a<\<^sub>kb\<rbrakk> \<Longrightarrow> b\<le>\<^sub>ka" by (blast dest: kt_not)
lemma kr_kt: "\<lbrakk>a\<le>\<^sub>kb; b<\<^sub>kc\<rbrakk> \<Longrightarrow> a<\<^sub>kc"
  by (rule ktI, rule kr_trans, assumption, rule kt_le, assumption, blast dest: kt_noteq)
lemma kt_kr: "\<lbrakk>a<\<^sub>kb; b\<le>\<^sub>kc\<rbrakk> \<Longrightarrow> a<\<^sub>kc"
  by (rule ktI, rule kr_trans, rule kt_le, assumption+, blast dest: kt_noteq)
lemma kt_trans: "\<lbrakk>a<\<^sub>kb; b<\<^sub>kc\<rbrakk> \<Longrightarrow> a<\<^sub>kc" by (rule kr_kt, rule kt_le, assumption+)
lemma kr_cases: "a\<le>\<^sub>kb \<Longrightarrow> a=b \<or> a<\<^sub>kb" unfolding lessK_def by blast
lemma kr_strict: "\<lbrakk>a\<le>\<^sub>kb; \<not>b\<le>\<^sub>ka\<rbrakk> \<Longrightarrow> a<\<^sub>kb" by (rule ktI, assumption, auto)

lemma kr_add_left:
  assumes a: "a\<le>\<^sub>kb" and c: "c\<in>K"
  shows "c+\<^sub>ka\<le>\<^sub>kc+\<^sub>kb"
  by (subst ka_sym[OF c kl[OF a]], subst ka_sym[OF c kr[OF a]], rule kr_add[OF a c])

lemma kr_plus: "\<lbrakk>a\<le>\<^sub>kb; c\<le>\<^sub>kd\<rbrakk> \<Longrightarrow> a+\<^sub>kc\<le>\<^sub>kb+\<^sub>kd"
  by (rule kr_trans, rule kr_add, assumption, rule kl, assumption,
      rule kr_add_left, assumption, rule kr, assumption)

lemma kt_add:
  assumes a: "a<\<^sub>kb" and c: "c\<in>K"
  shows "a+\<^sub>kc<\<^sub>kb+\<^sub>kc"
  by (rule ktI[OF kr_add[OF kt_le[OF a] c]], rule notI, rule notE[OF kt_ne[OF a]], rule ka_right[OF ktl[OF a] ktr[OF a] c], assumption)

lemma kt_add_left:
  assumes a: "a<\<^sub>kb" and c: "c\<in>K"
  shows "c+\<^sub>ka<\<^sub>kc+\<^sub>kb"
  by (subst ka_sym[OF c ktl[OF a]], subst ka_sym[OF c ktr[OF a]], rule kt_add[OF a c])

lemma kr_cancel_add:
  assumes a: "a\<in>K" and b: "b\<in>K" and c: "c\<in>K" and e: "a+\<^sub>kc\<le>\<^sub>kb+\<^sub>kc"
  shows "a\<le>\<^sub>kb"
  using kr_add[OF e kneg[OF c]] by (simp only: ka_assoc[OF a c kneg[OF c]] ka_assoc[OF b c kneg[OF c]] ka_inv[OF c] ka_zero[OF a] ka_zero[OF b])

lemma kt_cancel_add:
  assumes a: "a\<in>K" and b: "b\<in>K" and c: "c\<in>K" and e: "a+\<^sub>kc<\<^sub>kb+\<^sub>kc"
  shows "a<\<^sub>kb"
  by (rule ktI[OF kr_cancel_add[OF a b c kt_le[OF e]]], use kt_ne[OF e] in auto)

lemma kr_add_pos:
  assumes a: "a\<in>K" and e: "z0\<le>\<^sub>kb"
  shows "a\<le>\<^sub>ka+\<^sub>kb" using kr_add_left[OF e a] by (simp add: a)
lemma kt_add_pos:
  assumes a: "a\<in>K" and e: "z0<\<^sub>kb"
  shows "a<\<^sub>ka+\<^sub>kb" using kt_add_left[OF e a] by (simp add: a)

lemma kr_neg:
  assumes x: "a\<le>\<^sub>kb"
  shows "negK(b)\<le>\<^sub>knegK(a)"
proof -
  note a=kl[OF x] and b=kr[OF x]
  have t: "a+\<^sub>knegK(b)\<le>\<^sub>kz0" using kr_add[OF x kneg[OF b]] by (simp add: b)
  show ?thesis using kr_add_left[OF t kneg[OF a]] by (simp only: ka_assoc[OF kneg[OF a] a kneg[OF b],symmetric]
      ka_inv0[OF a] ka_0[OF kneg[OF b]] ka_zero[OF kneg[OF a]])
qed

lemma kt_neg:
  assumes x: "a<\<^sub>kb"
  shows "negK(b)<\<^sub>knegK(a)"
  by (rule kr_strict[OF kr_neg[OF kt_le[OF x]]], rule notI, drule kr_neg, use kt_noteq[OF x] in \<open>simp add: ktl[OF x] ktr[OF x]\<close>)

lemma kr_neg_zero: "a\<le>\<^sub>kz0 \<Longrightarrow> z0\<le>\<^sub>knegK(a)" by (drule kr_neg, simp)
lemma kt_neg_zero: "a<\<^sub>kz0 \<Longrightarrow> z0<\<^sub>knegK(a)" by (drule kt_neg, simp)
lemma kr_zero_neg: "z0\<le>\<^sub>ka \<Longrightarrow> negK(a)\<le>\<^sub>kz0" by (drule kr_neg, simp)
lemma kt_zero_neg: "z0<\<^sub>ka \<Longrightarrow> negK(a)<\<^sub>kz0" by (drule kt_neg, simp)

end

end
