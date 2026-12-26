theory Balanced_Kernel
 imports Sum_Probes Block_Readings
begin

section \<open>All sufficiently large finite subsets of a block\<close>

definition beyond :: "[i,i\<Rightarrow>o]\<Rightarrow>o" where
  "beyond(C,P) \<equiv> \<exists>F\<in>Fin(C). \<forall>G\<in>Fin(C). F\<subseteq>G \<longrightarrow> P(G)"

lemma beyond_intro:
  assumes f: "F\<in>Fin(C)" and h: "\<And>G. \<lbrakk>G\<in>Fin(C); F\<subseteq>G\<rbrakk> \<Longrightarrow> P(G)"
  shows "beyond(C,P)" by (unfold beyond_def, rule bexI[where x=F], intro ballI impI, rule h, assumption+, rule f)
lemma beyond_all:
  "(\<And>G. G\<in>Fin(C) \<Longrightarrow> P(G)) \<Longrightarrow> beyond(C,P)" by (rule beyond_intro[OF Fin.emptyI], assumption+)
lemma beyond_mp:
  assumes p: "beyond(C,P)" and h: "\<And>G. \<lbrakk>G\<in>Fin(C); P(G)\<rbrakk> \<Longrightarrow> Q(G)"
  shows "beyond(C,Q)"
proof -
  obtain F where f: "F\<in>Fin(C)" and a: "\<forall>G\<in>Fin(C). F\<subseteq>G \<longrightarrow> P(G)"
    by (rule bexE[OF p[unfolded beyond_def]], rule that, assumption+)
  show ?thesis by (rule beyond_intro[OF f], rule h, assumption, rule mp, rule bspec[OF a], assumption+)
qed
lemma beyond_two:
  assumes p: "beyond(C,P)" and q: "beyond(C,Q)" and h: "\<And>G. \<lbrakk>G\<in>Fin(C); P(G); Q(G)\<rbrakk> \<Longrightarrow> R(G)"
  shows "beyond(C,R)"
proof -
  obtain F where f: "F\<in>Fin(C)" and a: "\<forall>G\<in>Fin(C). F\<subseteq>G \<longrightarrow> P(G)" by (rule bexE[OF p[unfolded beyond_def]], rule that, assumption+)
  obtain D where d: "D\<in>Fin(C)" and b: "\<forall>G\<in>Fin(C). D\<subseteq>G \<longrightarrow> Q(G)" by (rule bexE[OF q[unfolded beyond_def]], rule that, assumption+)
  show ?thesis by (rule beyond_intro[OF Fin_UnI[OF f d]], rule h, assumption, rule mp, rule bspec[OF a], assumption, rule subset_trans[OF Un_upper1], assumption, rule mp, rule bspec[OF b], assumption, rule subset_trans[OF Un_upper2], assumption)
qed

lemma beyond_some:
  assumes p: "beyond(C,P)" and f: "F\<in>Fin(C)"
  obtains G where "G\<in>Fin(C)" and "F\<subseteq>G" and "P(G)"
proof -
  obtain D where d: "D\<in>Fin(C)" and b: "\<forall>G\<in>Fin(C). D\<subseteq>G \<longrightarrow> P(G)" by (rule bexE[OF p[unfolded beyond_def]], rule that, assumption+)
  note g=Fin_UnI[OF f d]
  show thesis by (rule that[OF g Un_upper1 mp[OF bspec[OF b g] Un_upper2]])
qed

locale block_space = sum_space +
  fixes L :: i
  assumes blocks: "separate_blocks(X,L)"
begin

definition vanishes :: "[i,i]\<Rightarrow>o" where
  "vanishes(v,C) \<equiv> \<forall>\<epsilon>\<in>K. z0<\<^sub>k\<epsilon> \<longrightarrow> beyond(C,\<lambda>F. mag(fsum(v,F))\<le>\<^sub>k\<epsilon>)"

definition kernel :: i where
  "kernel \<equiv> {v\<in>sums.capped. \<forall>C\<in>L. vanishes(v,C)}"

lemma block_sub: "C\<in>L \<Longrightarrow> C\<subseteq>X" using blocks unfolding separate_blocks_def by blast
lemma block_finite: "\<lbrakk>C\<in>L; F\<in>Fin(C)\<rbrakk> \<Longrightarrow> F\<in>Fin(X)" by (rule subsetD[OF Fin_mono[OF block_sub]], assumption+)
lemma kernel_sub: "kernel\<subseteq>sums.capped" unfolding kernel_def by blast
lemma ker_cap: "v\<in>kernel \<Longrightarrow> v\<in>sums.capped" by (rule subsetD[OF kernel_sub], assumption)
lemmas ker_fun=sums.capF[OF ker_cap]

lemma kerI:
  assumes v: "v\<in>sums.capped" and h: "\<And>C d. \<lbrakk>C\<in>L; z0<\<^sub>kd\<rbrakk> \<Longrightarrow> beyond(C,\<lambda>F. mag(fsum(v,F))\<le>\<^sub>kd)"
  shows "v\<in>kernel" unfolding kernel_def vanishes_def by (rule CollectI, rule v, intro ballI impI, rule h, assumption+)
lemma kerD:
  assumes v: "v\<in>kernel" and c: "C\<in>L" and d: "z0<\<^sub>kd"
  shows "beyond(C,\<lambda>F. mag(fsum(v,F))\<le>\<^sub>kd)"
  using v c d ktr[OF d] unfolding kernel_def vanishes_def by blast

lemma ker_zero: "nullv(X)\<in>kernel"
proof (rule kerI[OF sums.cap_zero], rule beyond_all)
  fix C d F assume c: "C\<in>L" and d: "z0<\<^sub>kd" and f: "F\<in>Fin(C)"
  show "mag(fsum(nullv(X),F))\<le>\<^sub>kd" by (subst fsum_zero[OF block_finite[OF c f]], subst mag_0, rule kt_le[OF d])
qed


lemma ker_plus:
  assumes x: "x\<in>kernel" and y: "y\<in>kernel"
  shows "vplus(X,x,y)\<in>kernel"
proof (rule kerI[OF sums.cap_plus[OF ker_cap[OF x] ker_cap[OF y]]])
  fix C d assume c: "C\<in>L" and d: "z0<\<^sub>kd"
  obtain a where a: "z0<\<^sub>ka" and e: "a+\<^sub>ka=d" using halve[OF d] by blast
  show "beyond(C,\<lambda>F. mag(fsum(vplus(X,x,y),F))\<le>\<^sub>kd)"
  proof (rule beyond_two[OF kerD[OF x c a] kerD[OF y c a]])
    fix F assume f: "F\<in>Fin(C)" and v: "mag(fsum(x,F))\<le>\<^sub>ka" and w: "mag(fsum(y,F))\<le>\<^sub>ka"
    note u=block_finite[OF c f] and l=ker_fun[OF x] and r=ker_fun[OF y]
    show "mag(fsum(vplus(X,x,y),F))\<le>\<^sub>kd"
      by (subst fsum_plus[OF l r u], subst e[symmetric],
          rule kr_trans[OF mag_triangle[OF fsum_in[OF l u] fsum_in[OF r u]] kr_plus[OF v w]])
  qed
qed

lemma ker_diff:
  assumes x: "x\<in>kernel" and y: "y\<in>kernel"
  shows "vdiff(X,x,y)\<in>kernel"
proof (rule kerI[OF sums.cap_diff[OF ker_cap[OF x] ker_cap[OF y]]])
  fix C d assume c: "C\<in>L" and d: "z0<\<^sub>kd"
  obtain a where a: "z0<\<^sub>ka" and e: "a+\<^sub>ka=d" using halve[OF d] by blast
  show "beyond(C,\<lambda>F. mag(fsum(vdiff(X,x,y),F))\<le>\<^sub>kd)"
  proof (rule beyond_two[OF kerD[OF x c a] kerD[OF y c a]])
    fix F assume f: "F\<in>Fin(C)" and v: "mag(fsum(x,F))\<le>\<^sub>ka" and w: "mag(fsum(y,F))\<le>\<^sub>ka"
    note u=block_finite[OF c f] and l=ker_fun[OF x] and r=ker_fun[OF y]
    show "mag(fsum(vdiff(X,x,y),F))\<le>\<^sub>kd"
      by (subst fsum_diff[OF l r u], subst e[symmetric],
          rule kr_trans[OF mag_sub[OF fsum_in[OF l u] fsum_in[OF r u]] kr_plus[OF v w]])
  qed
qed

lemma ker_scale:
  assumes a: "a\<in>K" and v: "v\<in>kernel"
  shows "vscale(X,a,v)\<in>kernel"
proof (cases "a=z0")
  case True
  show ?thesis by (simp only: True vm_scale0[OF ker_fun[OF v]] ker_zero)
next
  case False
  note p=mag_gt[OF a False] and x=ker_fun[OF v]
  show ?thesis
  proof (rule kerI[OF sums.cap_scale[OF a ker_cap[OF v]]])
    fix C d assume c: "C\<in>L" and d: "z0<\<^sub>kd"
    let ?q="quotientK(d,mag(a))"
    show "beyond(C,\<lambda>F. mag(fsum(vscale(X,a,v),F))\<le>\<^sub>kd)"
    proof (rule beyond_mp[OF kerD[OF v c kq_pos[OF d p]]])
      fix F assume f: "F\<in>Fin(C)" and u: "mag(fsum(v,F))\<le>\<^sub>k?q"
      note b=block_finite[OF c f]
      show "mag(fsum(vscale(X,a,v),F))\<le>\<^sub>kd"
        using kr_mul[OF kt_le[OF p] u] by (simp only: fsum_scale[OF a x b]
           mag_prod[OF a fsum_in[OF x b]] kq_times[OF ktr[OF d] p])
    qed
  qed
qed

lemma kernel_space: "subspace(X,kernel)"
  by (unfold subspace_def, rule conjI[OF subset_trans[OF kernel_sub sums.capS] conjI[OF ker_zero]],
      intro conjI ballI, rule ker_plus, assumption+, rule ker_diff, assumption+, rule ker_scale, assumption+)

lemma kernel_closed: "sums.stable(kernel)"
proof (unfold sums.stable_def, intro ballI impI)
  fix x assume x: "x\<in>sums.capped"
    and approx: "\<forall>d\<in>K. z0<\<^sub>kd \<longrightarrow> (\<exists>y\<in>kernel. \<forall>t\<in>Fin(X). mag(fsum(y,t)-\<^sub>kfsum(x,t))\<le>\<^sub>kd)"
  show "x\<in>kernel"
  proof (rule kerI[OF x])
    fix C d assume c: "C\<in>L" and d: "z0<\<^sub>kd"
    obtain a where p: "z0<\<^sub>ka" and e: "a+\<^sub>ka=d" using halve[OF d] by blast
    obtain y where y: "y\<in>kernel" and u: "\<forall>t\<in>Fin(X). mag(fsum(y,t)-\<^sub>kfsum(x,t))\<le>\<^sub>ka"
      using mp[OF bspec[OF approx ktr[OF p]] p] by blast
    show "beyond(C,\<lambda>F. mag(fsum(x,F))\<le>\<^sub>kd)"
    proof (rule beyond_mp[OF kerD[OF y c p]])
      fix F assume f: "F\<in>Fin(C)" and q: "mag(fsum(y,F))\<le>\<^sub>ka"
      note t=block_finite[OF c f] and v=fsum_in[OF sums.capF[OF x] t] and w=fsum_in[OF ker_fun[OF y] t]
      show "mag(fsum(x,F))\<le>\<^sub>kd" by (subst e[symmetric], rule mag_near[OF v w _ q],
          subst mag_sym[OF v w], rule bspec[OF u t])
    qed
  qed
qed

theorem kernel_banach: "banach_on(X,kernel,sums.probe_norm(kernel))"
  by (rule sums.stable_banach[OF kernel_space kernel_sub kernel_closed])

theorem kernel_classified: "classified(X,digits,field_code,kernel)"
  unfolding classified_def by (rule conjI[OF digits_order conjI[OF signed_inj conjI[OF signed_bits_zero]]],
    rule ballI, rule sum_classified[OF kernel_sub], assumption)

end

end
