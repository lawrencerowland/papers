theory Hamel_Coordinates
 imports Linear_Combinations
begin

context vector_ops
begin

section \<open>The coordinate map obtained from uniqueness of finite expansions\<close>

definition coeffs :: "i\<Rightarrow>i" where
  "coeffs(B) \<equiv> (\<lambda>x\<in>V. THE c. c\<in>smallv(B) \<and> expansion(B,c)=x)"

lemma basis_subset: "hamel(V,org,P,R,B) \<Longrightarrow> B\<subseteq>V" unfolding hamel_def by (erule conjunct1)

lemma basis_unique:
  assumes h: "hamel(V,org,P,R,B)" and x: "x\<in>V"
  shows "\<exists>!c. c\<in>smallv(B) \<and> expansion(B,c)=x"
  by (rule bspec[OF conjunct2[OF h[unfolded hamel_def]] x])

lemma coords_of:
  assumes h: "hamel(V,org,P,R,B)" and x: "x\<in>V"
  shows "coeffs(B)`x\<in>smallv(B) \<and> expansion(B,coeffs(B)`x)=x"
  by (unfold coeffs_def, simp only: beta[OF x], rule theI[OF basis_unique[OF h x]])

lemmas coeff_word=conjunct1[OF coords_of]
lemmas coeff_expand=conjunct2[OF coords_of]

lemma coeff_recover:
  assumes h: "hamel(V,org,P,R,B)" and c: "c\<in>smallv(B)"
  shows "coeffs(B)`expansion(B,c)=c"
proof -
  note t=expand_in[OF basis_subset[OF h] c]
  have r: "\<And>d. d\<in>smallv(B) \<and> expansion(B,d)=expansion(B,c) \<Longrightarrow> d=c"
    by (rule ex1E[OF basis_unique[OF h t]], rule trans, erule_tac x=d in allE,
       erule mp, assumption, rule sym, erule_tac x=c in allE, erule mp, rule conjI[OF c refl])
  show ?thesis by (rule r[OF coords_of[OF h t]])
qed

lemma coeff_type:
  assumes h: "hamel(V,org,P,R,B)"
  shows "coeffs(B)\<in>V -> smallv(B)"
  unfolding coeffs_def by (rule lam_type, rule conjunct1, rule theI, rule basis_unique[OF h], assumption)

lemma coeff_bij:
  assumes h: "hamel(V,org,P,R,B)"
  shows "coeffs(B)\<in>bij(V,smallv(B))"
proof -
  have a: "coeffs(B)\<in>inj(V,smallv(B))"
  proof (unfold inj_def, rule CollectI, rule coeff_type[OF h], intro ballI impI)
    fix x y assume x: "x\<in>V" and y: "y\<in>V" and e: "coeffs(B)`x=coeffs(B)`y"
    show "x=y" by (rule trans[OF coeff_expand[OF h x,symmetric]], simp only: e coeff_expand[OF h y])
  qed
  have b: "coeffs(B)\<in>surj(V,smallv(B))"
  proof (unfold surj_def, rule CollectI, rule coeff_type[OF h], rule ballI)
    fix c assume c: "c\<in>smallv(B)"
    show "\<exists>x\<in>V. coeffs(B)`x=c" by (rule bexI[where x="expansion(B,c)"],
        rule coeff_recover[OF h c], rule expand_in[OF basis_subset[OF h] c])
  qed
  show ?thesis unfolding bij_def by (rule IntI[OF a b])
qed



lemma coeff_plus:
  assumes h: "hamel(V,org,P,R,B)" and x: "x\<in>V" and y: "y\<in>V"
  shows "coeffs(B)`(x+\<^sub>vy)=vplus(B,coeffs(B)`x,coeffs(B)`y)"
proof -
  note a=coeff_word[OF h x] and b=coeff_word[OF h y]
  show ?thesis using coeff_recover[OF h sv_p[OF a b]]
    by (simp only: expand_plus[OF basis_subset[OF h] a b] coeff_expand[OF h x] coeff_expand[OF h y])
qed

lemma coeff_diff:
  assumes h: "hamel(V,org,P,R,B)" and x: "x\<in>V" and y: "y\<in>V"
  shows "coeffs(B)`(x-\<^sub>vy)=vdiff(B,coeffs(B)`x,coeffs(B)`y)"
proof -
  note a=coeff_word[OF h x] and b=coeff_word[OF h y]
  show ?thesis using coeff_recover[OF h sv_d[OF a b]]
    by (simp only: expand_diff[OF basis_subset[OF h] a b] coeff_expand[OF h x] coeff_expand[OF h y])
qed

lemma coeff_scale:
  assumes h: "hamel(V,org,P,R,B)" and a: "a\<in>K" and x: "x\<in>V"
  shows "coeffs(B)`(a*\<^sub>vx)=vscale(B,a,coeffs(B)`x)"
  using coeff_recover[OF h sv_m[OF a coeff_word[OF h x]]]
  by (simp only: expand_scale[OF basis_subset[OF h] a coeff_word[OF h x]] coeff_expand[OF h x])

theorem hamel_coordinates:
  assumes h: "hamel(V,org,P,R,B)" and v: "subspace(I,V)" and n: "org=nullv(I)"
     and p: "\<And>x y. \<lbrakk>x\<in>V; y\<in>V\<rbrakk> \<Longrightarrow> x+\<^sub>vy=vplus(I,x,y)"
     and m: "\<And>a x. \<lbrakk>a\<in>K; x\<in>V\<rbrakk> \<Longrightarrow> a*\<^sub>vx=vscale(I,a,x)"
  shows "coordinates(I,V,B,coeffs(B))"
proof -
  have d: "\<And>x y. \<lbrakk>x\<in>V; y\<in>V\<rbrakk> \<Longrightarrow> x-\<^sub>vy=vdiff(I,x,y)"
  proof -
    fix x y assume x: "x\<in>V" and y: "y\<in>V"
    show "x-\<^sub>vy=vdiff(I,x,y)" by (unfold vsubtraction_def, subst p[OF x scale_closed[OF kneg[OF k1] y]],
       subst m[OF kneg[OF k1] y], rule sym, rule negative_word[OF sb_fun[OF v x] sb_fun[OF v y]])
  qed
  have l: "vlinear(I,V,B,smallv(B),coeffs(B))"
    by (unfold vlinear_def, rule conjI[OF coeff_type[OF h]], intro conjI ballI,
        subst p[symmetric], assumption+, rule coeff_plus[OF h], assumption+,
        subst d[symmetric], assumption+, rule coeff_diff[OF h], assumption+,
        subst m[symmetric], assumption+, rule coeff_scale[OF h], assumption+)
  show ?thesis unfolding coordinates_def by (rule conjI[OF v conjI[OF l coeff_bij[OF h]]])
qed

end

end
