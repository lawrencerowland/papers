theory Probe_Completion
 imports Probe_Norm
begin

context probes
begin
section \<open>Uniform Cauchy bounds pass to the pointwise limit\<close>

definition stable :: "i\<Rightarrow>o" where
  "stable(V) \<equiv> \<forall>x\<in>capped. (\<forall>d\<in>K. z0<\<^sub>kd \<longrightarrow> (\<exists>y\<in>V. \<forall>t\<in>T. mag(read(y,t)-\<^sub>kread(x,t))\<le>\<^sub>kd)) \<longrightarrow> x\<in>V"

definition point_limit :: "i\<Rightarrow>i" where
  "point_limit(s) \<equiv> (\<lambda>i\<in>I. limK(\<lambda>n. s`n`i))"

abbreviation proc where "proc(V,s) \<equiv> cauchyV(\<lambda>x y. vdiff(I,x,y),probe_norm(V),s)"

lemma coord_cauchy:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and s: "s\<in>nat -> V"
    and p: "proc(V,s)" and i: "i\<in>I"
  shows "cauchyK(\<lambda>n. s`n`i)"
proof (rule cauchy_intro)
  fix n assume n: "n\<in>nat"
  show "s`n`i\<in>K" by (rule v_at[OF sb_fun[OF v apply_type[OF s n]] i])
next
  fix \<epsilon> assume e: "z0<\<^sub>k\<epsilon>"
  obtain N where N: "N\<in>nat" and u: "\<forall>n\<in>nat. \<forall>m\<in>nat. N\<le>n \<longrightarrow> N\<le>m \<longrightarrow> probe_norm(V)`vdiff(I,s`n,s`m)\<le>\<^sub>k\<epsilon>"
    using cv_bound[OF p e] by blast
  show "\<exists>N\<in>nat. \<forall>n\<in>nat. \<forall>m\<in>nat. N\<le>n \<longrightarrow> N\<le>m \<longrightarrow> mag(s`n`i-\<^sub>ks`m`i)\<le>\<^sub>k\<epsilon>"
  proof (rule bexI[where x=N], intro ballI impI)
    fix n m assume n: "n\<in>nat" and m: "m\<in>nat" and x: "N\<le>n" and y: "N\<le>m"
    note d=sb_d[OF v apply_type[OF s n] apply_type[OF s m]]
    have h: "probe_norm(V)`vdiff(I,s`n,s`m)\<le>\<^sub>k\<epsilon>" by (rule mp[OF mp[OF bspec[OF bspec[OF u n] m] x] y])
    show "mag(s`n`i-\<^sub>ks`m`i)\<le>\<^sub>k\<epsilon>" by (subst vd_at[OF i,symmetric],
        rule kr_trans[OF bound_coord[OF subsetD[OF b d] i]], subst norm_read[OF d,symmetric], rule h)
  next
    show "N\<in>nat" by (rule N)
  qed
qed

lemma point_limit_in:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and s: "s\<in>nat -> V" and p: "proc(V,s)"
  shows "point_limit(s)\<in>I -> K" unfolding point_limit_def
  by (rule lam_type, rule limit_value[OF coord_cauchy[OF v b s p]], assumption)

lemma point_convergence:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and s: "s\<in>nat -> V" and p: "proc(V,s)"
    and t: "t\<in>T"
  shows "tendsK(\<lambda>n. read(s`n,t),read(point_limit(s),t))"
proof -
  have u: "s\<in>nat -> (I -> K)" by (rule fun_weaken_type[OF s sb_sub[OF v]])
  show ?thesis by (rule plimit[OF u point_limit_in[OF v b s p] t],
        unfold point_limit_def, subst beta, assumption, rule cauchy_converges[OF coord_cauchy[OF v b s p]], assumption)
qed

lemma point_close:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and s: "s\<in>nat -> V" and p: "proc(V,s)" and e: "z0<\<^sub>k\<epsilon>"
  shows "late(\<lambda>n. \<forall>t\<in>T. mag(read(s`n,t)-\<^sub>kread(point_limit(s),t))\<le>\<^sub>k\<epsilon>)"
proof (rule late_mp[OF cv_late[OF p e]], rule ballI)
  fix n t assume n: "n\<in>nat" and h: "late(\<lambda>j. probe_norm(V)`vdiff(I,s`n,s`j)\<le>\<^sub>k\<epsilon>)" and t: "t\<in>T"
  note x=apply_type[OF s n] and a=sb_fun[OF v x]
  have u: "tendsK(\<lambda>j. read(s`n,t)-\<^sub>kread(s`j,t),read(s`n,t)-\<^sub>kread(point_limit(s),t))"
    by (rule tends_diff[OF tends_const[OF probed[OF a t]] point_convergence[OF v b s p t]])
  show "mag(read(s`n,t)-\<^sub>kread(point_limit(s),t))\<le>\<^sub>k\<epsilon>"
  proof (rule tends_bound[OF u], rule late_mp[OF h])
    fix j assume j: "j\<in>nat" and l: "probe_norm(V)`vdiff(I,s`n,s`j)\<le>\<^sub>k\<epsilon>"
    note y=apply_type[OF s j] and d=sb_d[OF v x y]
    show "mag(read(s`n,t)-\<^sub>kread(s`j,t))\<le>\<^sub>k\<epsilon>" by (subst p_diff[OF a sb_fun[OF v y] t,symmetric],
      rule kr_trans[OF bound_probe[OF subsetD[OF b d] t]], subst norm_read[OF d,symmetric], rule l)
  qed
qed



lemma point_approximation:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and s: "s\<in>nat -> V" and p: "proc(V,s)" and e: "z0<\<^sub>k\<epsilon>"
  shows "\<exists>y\<in>V. \<forall>t\<in>T. mag(read(y,t)-\<^sub>kread(point_limit(s),t))\<le>\<^sub>k\<epsilon>"
  by (rule late_some[OF point_close[OF v b s p e]], rule bexI, assumption, rule apply_type[OF s], assumption)

lemma point_capped:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and s: "s\<in>nat -> V" and p: "proc(V,s)"
  shows "point_limit(s)\<in>capped"
proof -
  obtain y where y: "y\<in>V" and h: "\<forall>t\<in>T. mag(read(y,t)-\<^sub>kread(point_limit(s),t))\<le>\<^sub>ku1"
    using point_approximation[OF v b s p kt_one] by blast
  note u=subsetD[OF b y] and f=point_limit_in[OF v b s p]
  show ?thesis
  proof (rule capI[OF f kr_sum_nn[OF bound_nn[OF u] kr_one]])
    fix t assume t: "t\<in>T"
    note a=probed[OF f t] and d=probed[OF sb_fun[OF v y] t]
    show "mag(read(point_limit(s),t))\<le>\<^sub>kbound(y)+\<^sub>ku1"
      by (rule mag_near[OF a d _ bound_probe[OF u t]], subst mag_sym[OF a d], rule bspec[OF h t])
  qed
qed

lemma stable_point:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and h: "stable(V)"
    and s: "s\<in>nat -> V" and p: "proc(V,s)"
  shows "point_limit(s)\<in>V"
  by (rule mp[OF bspec[OF h[unfolded stable_def] point_capped[OF v b s p]]],
      intro ballI impI, rule point_approximation[OF v b s p], assumption)

lemma uniform_convergence:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and h: "stable(V)"
    and s: "s\<in>nat -> V" and p: "proc(V,s)"
  shows "tendsV(\<lambda>x y. vdiff(I,x,y),probe_norm(V),s,point_limit(s))"
proof (unfold tendsV_def, intro ballI impI)
  fix \<epsilon> assume ek: "\<epsilon>\<in>K" and e: "z0<\<^sub>k\<epsilon>"
  note y=stable_point[OF v b h s p]
  show "late(\<lambda>n. probe_norm(V)`vdiff(I,s`n,point_limit(s))\<le>\<^sub>k\<epsilon>)"
  proof (rule late_mp[OF point_close[OF v b s p e]])
    fix n assume n: "n\<in>nat" and u: "\<forall>t\<in>T. mag(read(s`n,t)-\<^sub>kread(point_limit(s),t))\<le>\<^sub>k\<epsilon>"
    note x=apply_type[OF s n] and d=sb_d[OF v x y]
    show "probe_norm(V)`vdiff(I,s`n,point_limit(s))\<le>\<^sub>k\<epsilon>"
      by (subst norm_read[OF d], rule boundI[OF subsetD[OF b d] kt_le[OF e]],
          subst p_diff[OF sb_fun[OF v x] sb_fun[OF v y]], assumption, rule bspec[OF u], assumption)
  qed
qed

theorem stable_banach:
  assumes v: "subspace(I,V)" and b: "V\<subseteq>capped" and h: "stable(V)"
  shows "banach_on(I,V,probe_norm(V))"
proof -
  have q: "completeV(V,\<lambda>x y. vdiff(I,x,y),probe_norm(V))"
  proof (unfold completeV_def, intro ballI impI)
    fix s assume s: "s\<in>nat -> V" and p: "proc(V,s)"
    show "\<exists>x\<in>V. tendsV(\<lambda>x y. vdiff(I,x,y),probe_norm(V),s,x)"
      by (rule bexI[where x="point_limit(s)"], rule uniform_convergence[OF v b h s p], rule stable_point[OF v b h s p])
  qed
  show ?thesis unfolding banach_on_def by (rule conjI[OF v conjI[OF norm_subspace[OF v b] q]])
qed

theorem capped_banach: "banach_on(I,capped,probe_norm(capped))"
  by (rule stable_banach[OF capped_space subset_refl], unfold stable_def, blast)

end

end
