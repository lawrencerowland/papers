theory Point_Operations
 imports Hamel_Coordinates
begin

context word_field
begin

section \<open>Representing a pointwise vector space by its set functions\<close>

definition point_add :: "[i,i]\<Rightarrow>i" where
  "point_add(I,V) \<equiv> (\<lambda>\<langle>x,y\<rangle>\<in>V\<times>V. vplus(I,x,y))"
definition point_mul :: "[i,i]\<Rightarrow>i" where
  "point_mul(I,V) \<equiv> (\<lambda>\<langle>a,x\<rangle>\<in>K\<times>V. vscale(I,a,x))"

lemma point_add_at:
  "\<lbrakk>x\<in>V; y\<in>V\<rbrakk> \<Longrightarrow> point_add(I,V)`\<langle>x,y\<rangle>=vplus(I,x,y)" unfolding point_add_def by simp
lemma point_mul_at:
  "\<lbrakk>a\<in>K; x\<in>V\<rbrakk> \<Longrightarrow> point_mul(I,V)`\<langle>a,x\<rangle>=vscale(I,a,x)" unfolding point_mul_def by simp
lemma point_add_type:
  assumes s: "subspace(I,V)"
  shows "point_add(I,V)\<in>V\<times>V -> V" unfolding point_add_def by (rule lam_type, erule SigmaE, simp add: sb_p[OF s])
lemma point_mul_type:
  assumes s: "subspace(I,V)"
  shows "point_mul(I,V)\<in>K\<times>V -> V" unfolding point_mul_def by (rule lam_type, erule SigmaE, simp add: sb_m[OF s])

lemma point_minus_at:
  assumes s: "subspace(I,V)" and x: "x\<in>V" and y: "y\<in>V"
  shows "vsubtraction(point_add(I,V),point_mul(I,V),x,y)=vdiff(I,x,y)"
proof -
  note t=sb_fun[OF s x] and u=sb_fun[OF s y]
  show ?thesis unfolding vsubtraction_def
    by (subst point_mul_at[OF kneg[OF k1] y], subst point_add_at[OF x sb_m[OF s kneg[OF k1] y]],
       rule fun_extension[OF vp_ok[OF t vm_ok[OF kneg[OF k1] u]] vd_ok[OF t u]],
       simp add: subK_def km_neg_left v_at[OF u])
qed

lemma scale_of_sum:
  assumes a: "a\<in>K" and x: "x\<in>I -> K" and y: "y\<in>I -> K"
  shows "vscale(I,a,vplus(I,x,y))=vplus(I,vscale(I,a,x),vscale(I,a,y))"
  by (rule fun_extension[OF vm_ok[OF a vp_ok[OF x y]] vp_ok[OF vm_ok[OF a x] vm_ok[OF a y]]],
      simp add: km_dist v_at[OF x] v_at[OF y] a)
lemma sum_of_scalars:
  assumes a: "a\<in>K" and b: "b\<in>K" and x: "x\<in>I -> K"
  shows "vscale(I,a+\<^sub>kb,x)=vplus(I,vscale(I,a,x),vscale(I,b,x))"
  by (rule fun_extension[OF vm_ok[OF kadd[OF a b] x] vp_ok[OF vm_ok[OF a x] vm_ok[OF b x]]],
      simp add: km_dist_r v_at[OF x] a b)
lemma scale_assoc:
  assumes a: "a\<in>K" and b: "b\<in>K" and x: "x\<in>I -> K"
  shows "vscale(I,a*\<^sub>kb,x)=vscale(I,a,vscale(I,b,x))"
  by (rule fun_extension[OF vm_ok[OF kmul[OF a b] x] vm_ok[OF a vm_ok[OF b x]]],
      simp add: km_assoc v_at[OF x] a b)

theorem point_structure:
  assumes s: "subspace(I,V)"
  shows "vector_structure(V,nullv(I),point_add(I,V),point_mul(I,V))"
proof -
  let ?P="point_add(I,V)" and ?R="point_mul(I,V)" and ?z="nullv(I)"
  have inv: "\<And>v. v\<in>V \<Longrightarrow> ?P`\<langle>v,?R`\<langle>negK(u1),v\<rangle>\<rangle>=?z"
    by (fold vsubtraction_def, subst point_minus_at[OF s], assumption+, rule vd_self[OF sb_fun[OF s]], assumption)
  note f=sb_fun[OF s] and p=sb_p[OF s] and m=sb_m[OF s] and z=sb_zero[OF s]
  show ?thesis unfolding vector_structure_def
    by (rule conjI[OF z conjI[OF point_add_type[OF s] conjI[OF point_mul_type[OF s]]]],
      intro conjI ballI, simp add: point_add_at z f, rule inv, assumption,
      simp add: point_mul_at f, simp add: point_mul_at f,
      subst point_add_at, assumption+, subst point_add_at, assumption+, rule vp_sym, (rule f, assumption)+,
      simp only: point_add_at p, rule vp_assoc, (rule f, assumption)+, simp add: point_mul_at z,
      simp only: point_mul_at point_add_at p m, rule scale_of_sum, assumption, (rule f, assumption)+,
      simp only: point_mul_at point_add_at m kadd, rule sum_of_scalars, assumption+, rule f, assumption,
      simp only: point_mul_at m kmul, rule scale_assoc, assumption+, rule f, assumption)
qed

theorem point_free:
  assumes s: "subspace(I,V)" and b: "hamel(V,nullv(I),point_add(I,V),point_mul(I,V),B)"
  shows "free_on(I,V)"
proof -
  interpret d: vector_ops K z0 u1 plusK multK negK V "nullv(I)" "point_add(I,V)" "point_mul(I,V)"
    by (unfold_locales, rule point_structure[OF s])
  show ?thesis unfolding free_on_def by (rule exI[where x=B], rule exI[where x="d.coeffs(B)"],
      rule d.hamel_coordinates[OF b s refl point_add_at point_mul_at])
qed


end

end
