theory Limit_Arithmetic
 imports Scalar_Limits
begin

context ordered_coefficients
begin
section \<open>Finite linear operations preserve limits\<close>

lemma tends_const:
  assumes a: "a\<in>K"
  shows "tendsK(\<lambda>n. a,a)" by (rule tends_intro, rule a, rule a, rule late_every,
      simp only: ks_self[OF a] mag_0, rule kt_le, assumption)

lemma tends_add:
  assumes a: "tendsK(F,x)" and b: "tendsK(G,y)"
  shows "tendsK(\<lambda>n. F(n)+\<^sub>kG(n),x+\<^sub>ky)"
proof -
  note x=tends_value[OF a] and y=tends_value[OF b] and f=tends_term[OF a] and g=tends_term[OF b]
  show ?thesis
  proof (rule tends_intro[OF kadd[OF x y]], rule kadd, rule f, assumption, rule g, assumption)
    fix \<epsilon> assume e: "z0<\<^sub>k\<epsilon>"
    obtain d where p: "z0<\<^sub>kd" and h: "d+\<^sub>kd=\<epsilon>" using halve[OF e] by blast
    show "late(\<lambda>n. mag((F(n)+\<^sub>kG(n))-\<^sub>k(x+\<^sub>ky))\<le>\<^sub>k\<epsilon>)"
    proof (rule late_two[OF tends_close[OF a p] tends_close[OF b p]])
      fix n assume n: "n\<in>nat" and u: "mag(F(n)-\<^sub>kx)\<le>\<^sub>kd" and v: "mag(G(n)-\<^sub>ky)\<le>\<^sub>kd"
      show "mag((F(n)+\<^sub>kG(n))-\<^sub>k(x+\<^sub>ky))\<le>\<^sub>k\<epsilon>"
        by (subst ks_add[OF f[OF n] g[OF n] x y], subst h[symmetric],
           rule kr_trans[OF mag_triangle[OF ksub[OF f[OF n] x] ksub[OF g[OF n] y]] kr_plus[OF u v]])
    qed
  qed
qed

lemma tends_diff:
  assumes a: "tendsK(F,x)" and b: "tendsK(G,y)"
  shows "tendsK(\<lambda>n. F(n)-\<^sub>kG(n),x-\<^sub>ky)"
proof -
  note x=tends_value[OF a] and y=tends_value[OF b] and f=tends_term[OF a] and g=tends_term[OF b]
  show ?thesis
  proof (rule tends_intro[OF ksub[OF x y]], rule ksub, rule f, assumption, rule g, assumption)
    fix \<epsilon> assume e: "z0<\<^sub>k\<epsilon>"
    obtain d where p: "z0<\<^sub>kd" and h: "d+\<^sub>kd=\<epsilon>" using halve[OF e] by blast
    show "late(\<lambda>n. mag((F(n)-\<^sub>kG(n))-\<^sub>k(x-\<^sub>ky))\<le>\<^sub>k\<epsilon>)"
    proof (rule late_two[OF tends_close[OF a p] tends_close[OF b p]])
      fix n assume n: "n\<in>nat" and u: "mag(F(n)-\<^sub>kx)\<le>\<^sub>kd" and v: "mag(G(n)-\<^sub>ky)\<le>\<^sub>kd"
      show "mag((F(n)-\<^sub>kG(n))-\<^sub>k(x-\<^sub>ky))\<le>\<^sub>k\<epsilon>"
        by (subst ks_exchange[OF f[OF n] g[OF n] x y], subst h[symmetric],
           rule kr_trans[OF mag_sub[OF ksub[OF f[OF n] x] ksub[OF g[OF n] y]] kr_plus[OF u v]])
    qed
  qed
qed

lemma tends_cong:
  assumes t: "tendsK(F,x)" and h: "\<And>n. n\<in>nat \<Longrightarrow> G(n)=F(n)" and y: "y=x"
  shows "tendsK(G,y)"
  by (subst y, rule tends_intro[OF tends_value[OF t]], subst h, assumption, rule tends_term[OF t], assumption,
      rule late_mp[OF tends_close[OF t]], assumption, subst h, assumption+)

lemma tends_bound:
  assumes a: "tendsK(F,x)" and l: "late(\<lambda>n. mag(F(n))\<le>\<^sub>kb)"
  shows "mag(x)\<le>\<^sub>kb"
proof -
  obtain i where i: "i\<in>nat" and u: "mag(F(i))\<le>\<^sub>kb" by (rule late_some[OF l], rule that, assumption+)
  note x=tends_value[OF a]
  show ?thesis
  proof (rule positive_tolerance[OF mag_in[OF x] kr[OF u]])
    fix \<epsilon> assume e: "z0<\<^sub>k\<epsilon>"
    obtain n where n: "n\<in>nat" and h: "mag(F(n)-\<^sub>kx)\<le>\<^sub>k\<epsilon> \<and> mag(F(n))\<le>\<^sub>kb"
      by (rule late_some[OF late_both[OF tends_close[OF a e] l]], rule that, assumption+)
    note f=tends_term[OF a n]
    show "mag(x)\<le>\<^sub>kb+\<^sub>k\<epsilon>" by (rule mag_near[OF x f _ conjunct2[OF h]], subst mag_sym[OF x f], rule conjunct1[OF h])
  qed
qed


end

end
