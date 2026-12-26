theory Probe_Norm
 imports Uniform_Probes
begin


lemma (in ordered_coefficients) kr_sum_nn:
  assumes x: "z0\<le>\<^sub>kx" and y: "z0\<le>\<^sub>ky"
  shows "z0\<le>\<^sub>kx+\<^sub>ky" using kr_plus[OF x y] by simp

context probes
begin

lemma probe_plus_bound:
  assumes x: "x\<in>capped" and y: "y\<in>capped" and t: "t\<in>T"
  shows "mag(read(vplus(I,x,y),t))\<le>\<^sub>kbound(x)+\<^sub>kbound(y)"
  by (subst p_add[OF capF[OF x] capF[OF y] t],
      rule kr_trans[OF mag_triangle[OF probed[OF capF[OF x] t] probed[OF capF[OF y] t]]
         kr_plus[OF bound_probe[OF x t] bound_probe[OF y t]]])

lemma probe_diff_bound:
  assumes x: "x\<in>capped" and y: "y\<in>capped" and t: "t\<in>T"
  shows "mag(read(vdiff(I,x,y),t))\<le>\<^sub>kbound(x)+\<^sub>kbound(y)"
  by (subst p_diff[OF capF[OF x] capF[OF y] t],
      rule kr_trans[OF mag_sub[OF probed[OF capF[OF x] t] probed[OF capF[OF y] t]]
         kr_plus[OF bound_probe[OF x t] bound_probe[OF y t]]])

lemma probe_scale_bound:
  assumes a: "a\<in>K" and x: "x\<in>capped" and t: "t\<in>T"
  shows "mag(read(vscale(I,a,x),t))\<le>\<^sub>kmag(a)*\<^sub>kbound(x)"
  by (subst p_scale[OF a capF[OF x] t], subst mag_prod[OF a probed[OF capF[OF x] t]],
      rule kr_mul[OF mag_nonneg[OF a] bound_probe[OF x t]])

lemma cap_plus:
  assumes x: "x\<in>capped" and y: "y\<in>capped"
  shows "vplus(I,x,y)\<in>capped"
  by (rule capI[OF vp_ok[OF capF[OF x] capF[OF y]] kr_sum_nn[OF bound_nn[OF x] bound_nn[OF y]] probe_plus_bound[OF x y]])

lemma cap_diff:
  assumes x: "x\<in>capped" and y: "y\<in>capped"
  shows "vdiff(I,x,y)\<in>capped"
  by (rule capI[OF vd_ok[OF capF[OF x] capF[OF y]] kr_sum_nn[OF bound_nn[OF x] bound_nn[OF y]] probe_diff_bound[OF x y]])

lemma cap_scale:
  assumes a: "a\<in>K" and x: "x\<in>capped"
  shows "vscale(I,a,x)\<in>capped"
  by (rule capI[OF vm_ok[OF a capF[OF x]] kr_product[OF mag_nonneg[OF a] bound_nn[OF x]] probe_scale_bound[OF a x]])

lemma capped_space: "subspace(I,capped)" unfolding subspace_def
  by (rule conjI[OF capS conjI[OF cap_zero]], intro conjI ballI, rule cap_plus, assumption+,
      rule cap_diff, assumption+, rule cap_scale, assumption+)

lemma triangle:
  assumes x: "x\<in>capped" and y: "y\<in>capped"
  shows "bound(vplus(I,x,y))\<le>\<^sub>kbound(x)+\<^sub>kbound(y)"
  by (rule boundI[OF cap_plus[OF x y] kr_sum_nn[OF bound_nn[OF x] bound_nn[OF y]] probe_plus_bound[OF x y]])

lemma homogeneous:
  assumes a: "a\<in>K" and x: "x\<in>capped"
  shows "bound(vscale(I,a,x))=mag(a)*\<^sub>kbound(x)"
proof (cases "a=z0")
  case True
  show ?thesis by (simp only: True vm_scale0[OF capF[OF x]] bound_zero mag_0 km_0[OF bound_in[OF x]])
next
  case False
  note d=cap_scale[OF a x] and p=mag_gt[OF a False]
  let ?h="bound(vscale(I,a,x))"
  let ?q="quotientK(?h,mag(a))"
  note q=kq_in[OF bound_in[OF d] p] and eq=kq_times[OF bound_in[OF d] p]
  have b: "z0\<le>\<^sub>k?q" by (rule kr_mul_cancel[OF k0 q p], simp only: eq km_zero[OF mag_in[OF a]] bound_nn[OF d])
  have m: "bound(x)\<le>\<^sub>k?q"
  proof (rule boundI[OF x b])
    fix t assume t: "t\<in>T"
    note r=probed[OF capF[OF x] t]
    show "mag(read(x,t))\<le>\<^sub>k?q"
      by (rule kr_mul_cancel[OF mag_in[OF r] q p], subst eq, subst mag_prod[OF a r,symmetric],
          subst p_scale[OF a capF[OF x] t,symmetric], rule bound_probe[OF d t])
  qed
  have low: "mag(a)*\<^sub>kbound(x)\<le>\<^sub>k?h" using kr_mul[OF mag_nonneg[OF a] m] by (simp only: eq)
  show ?thesis by (rule kr_anti[OF _ low],
      rule boundI[OF d kr_product[OF mag_nonneg[OF a] bound_nn[OF x]] probe_scale_bound[OF a x]])
qed

lemma norm_read: "v\<in>V \<Longrightarrow> probe_norm(V)`v=bound(v)" unfolding probe_norm_def by simp

lemma norm_type:
  assumes s: "V\<subseteq>capped"
  shows "probe_norm(V)\<in>V -> K" unfolding probe_norm_def
  by (rule lam_type, rule bound_in[OF subsetD[OF s]], assumption)

lemma norm_subspace:
  assumes v: "subspace(I,V)" and s: "V\<subseteq>capped"
  shows "normed(V,nullv(I),\<lambda>x y. vplus(I,x,y),\<lambda>a x. vscale(I,a,x),probe_norm(V))"
  unfolding normed_def
  by (intro conjI ballI, rule norm_type[OF s],
    subst norm_read, assumption, rule bound_nn[OF subsetD[OF s]], assumption,
    subst norm_read, assumption, rule bound_definite[OF subsetD[OF s]], assumption,
    simp only: norm_read sb_p[OF v], rule triangle, (rule subsetD[OF s], assumption)+,
    simp only: norm_read sb_m[OF v], rule homogeneous, assumption, rule subsetD[OF s], assumption)

end

end
