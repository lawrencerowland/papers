theory Uniform_Probes
 imports Banach_Premise
begin

section \<open>Suprema over families of finite readings\<close>

locale probes = real_field +
  fixes I T :: i and read :: "[i,i]\<Rightarrow>i"
  assumes probed: "\<lbrakk>v\<in>I -> K; t\<in>T\<rbrakk> \<Longrightarrow> read(v,t)\<in>K"
    and pzero: "t\<in>T \<Longrightarrow> read(nullv(I),t)=z0"
    and p_add: "\<lbrakk>x\<in>I -> K; y\<in>I -> K; t\<in>T\<rbrakk> \<Longrightarrow> read(vplus(I,x,y),t)=read(x,t)+\<^sub>kread(y,t)"
    and p_diff: "\<lbrakk>x\<in>I -> K; y\<in>I -> K; t\<in>T\<rbrakk> \<Longrightarrow> read(vdiff(I,x,y),t)=read(x,t)-\<^sub>kread(y,t)"
    and p_scale: "\<lbrakk>a\<in>K; x\<in>I -> K; t\<in>T\<rbrakk> \<Longrightarrow> read(vscale(I,a,x),t)=a*\<^sub>kread(x,t)"
    and single: "i\<in>I \<Longrightarrow> \<exists>t\<in>T. \<forall>v\<in>I -> K. read(v,t)=v`i"
    and plimit: "\<lbrakk>s\<in>nat -> (I -> K); v\<in>I -> K; t\<in>T;
       \<And>i. i\<in>I \<Longrightarrow> tendsK(\<lambda>n. s`n`i,v`i)\<rbrakk> \<Longrightarrow> tendsK(\<lambda>n. read(s`n,t),read(v,t))"
begin

definition capped :: i where
  "capped \<equiv> {v\<in>I -> K. \<exists>b. z0\<le>\<^sub>kb \<and> (\<forall>t\<in>T. mag(read(v,t))\<le>\<^sub>kb)}"

definition readings :: "i\<Rightarrow>i" where
  "readings(v) \<equiv> cons(z0,{mag(read(v,t)). t\<in>T})"

definition bound :: "i\<Rightarrow>i" where
  "bound(v) \<equiv> supK(readings(v))"

definition probe_norm :: "i\<Rightarrow>i" where
  "probe_norm(V) \<equiv> (\<lambda>v\<in>V. bound(v))"

lemma capI:
  assumes v: "v\<in>I -> K" and b: "z0\<le>\<^sub>kb" and e: "\<And>t. t\<in>T \<Longrightarrow> mag(read(v,t))\<le>\<^sub>kb"
  shows "v\<in>capped" unfolding capped_def by (rule CollectI, rule v, rule exI[where x=b], rule conjI[OF b], rule ballI, rule e, assumption)

lemma capF: "v\<in>capped \<Longrightarrow> v\<in>I -> K" unfolding capped_def by blast
lemma capS: "capped\<subseteq>I -> K" unfolding capped_def by blast

lemma cap_upper:
  assumes b: "z0\<le>\<^sub>kb" and e: "\<And>t. t\<in>T \<Longrightarrow> mag(read(v,t))\<le>\<^sub>kb"
  shows "upperK(readings(v),b)" unfolding readings_def by (rule upper_intro[OF kr[OF b]],
      erule consE, hypsubst, rule b, erule RepFunE, hypsubst, rule e, assumption)

lemma cap_bounded:
  assumes v: "v\<in>capped"
  shows "boundedK(readings(v))"
proof -
  obtain b where b: "z0\<le>\<^sub>kb" and h: "\<forall>t\<in>T. mag(read(v,t))\<le>\<^sub>kb" using v unfolding capped_def by blast
  have z: "z0\<in>readings(v)" unfolding readings_def by simp
  have u: "upperK(readings(v),b)" by (rule cap_upper[OF b], rule bspec[OF h], assumption)
  show ?thesis by (rule bounded_intro[OF z u])
qed

lemma bound_nn:
  assumes v: "v\<in>capped"
  shows "z0\<le>\<^sub>kbound(v)" unfolding bound_def by (rule sup_bounds[OF cap_bounded[OF v]], unfold readings_def, simp)
lemmas bound_in=kr[OF bound_nn]

lemma bound_probe:
  assumes v: "v\<in>capped" and t: "t\<in>T"
  shows "mag(read(v,t))\<le>\<^sub>kbound(v)"
  by (unfold bound_def, rule sup_bounds[OF cap_bounded[OF v]], unfold readings_def, rule consI2, rule RepFunI[OF t])

lemma bound_coord:
  assumes v: "v\<in>capped" and i: "i\<in>I"
  shows "mag(v`i)\<le>\<^sub>kbound(v)"
proof -
  obtain t where t: "t\<in>T" and h: "\<forall>w\<in>I -> K. read(w,t)=w`i" using single[OF i] by blast
  show ?thesis using bound_probe[OF v t] by (simp only: bspec[OF h capF[OF v]])
qed

lemma boundI:
  assumes v: "v\<in>capped" and b: "z0\<le>\<^sub>kb" and e: "\<And>t. t\<in>T \<Longrightarrow> mag(read(v,t))\<le>\<^sub>kb"
  shows "bound(v)\<le>\<^sub>kb" unfolding bound_def by (rule sup_least[OF cap_bounded[OF v] cap_upper[OF b e]])

lemma cap_zero: "nullv(I)\<in>capped" by (rule capI[OF null_ok kr_refl[OF k0]], simp add: pzero)

lemma bound_zero: "bound(nullv(I))=z0"
  by (rule kr_anti[OF _ bound_nn[OF cap_zero]], rule boundI[OF cap_zero kr_refl[OF k0]], simp add: pzero)

lemma bound_definite:
  assumes v: "v\<in>capped"
  shows "bound(v)=z0 \<longleftrightarrow> v=nullv(I)"
proof
  assume eq: "bound(v)=z0"
  show "v=nullv(I)"
  proof (rule iffD2[OF vz_eq[OF capF[OF v]]], rule ballI)
    fix i assume i: "i\<in>I"
    note a=v_at[OF capF[OF v] i]
    have l: "mag(v`i)\<le>\<^sub>kz0" using bound_coord[OF v i] by (simp only: eq)
    show "v`i=z0" by (rule iffD1[OF mag_vanish[OF a]], rule kr_anti[OF l mag_nonneg[OF a]])
  qed
next
  assume "v=nullv(I)" then show "bound(v)=z0" by (simp add: bound_zero)
qed

end

end
