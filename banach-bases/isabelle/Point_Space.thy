theory Point_Space
 imports Word_Field
begin

context word_field
begin

section \<open>Pointwise vector operations and finite supports\<close>

definition nullv :: "i\<Rightarrow>i" where
  "nullv(I) \<equiv> (\<lambda>i\<in>I. z0)"
definition unitv :: "[i,i]\<Rightarrow>i" where
  "unitv(I,j) \<equiv> (\<lambda>i\<in>I. if i=j then u1 else z0)"
definition vplus :: "[i,i,i]\<Rightarrow>i" where
  "vplus(I,x,y) \<equiv> (\<lambda>i\<in>I. x`i+\<^sub>ky`i)"
definition vdiff :: "[i,i,i]\<Rightarrow>i" where
  "vdiff(I,x,y) \<equiv> (\<lambda>i\<in>I. x`i-\<^sub>ky`i)"
definition vscale :: "[i,i,i]\<Rightarrow>i" where
  "vscale(I,a,x) \<equiv> (\<lambda>i\<in>I. a*\<^sub>kx`i)"
definition vsupp :: "[i,i]\<Rightarrow>i" where
  "vsupp(I,x) \<equiv> {i\<in>I. x`i\<noteq>z0}"
definition smallv :: "i\<Rightarrow>i" where
  "smallv(I) \<equiv> {x\<in>I -> K. Finite(vsupp(I,x))}"

lemma v_at: "\<lbrakk>x\<in>I -> K; i\<in>I\<rbrakk> \<Longrightarrow> x`i\<in>K" by (rule apply_type, assumption+)
lemma null_at [simp]: "i\<in>I \<Longrightarrow> nullv(I)`i=z0" unfolding nullv_def by simp
lemma unit_at: "i\<in>I \<Longrightarrow> unitv(I,j)`i=(if i=j then u1 else z0)" unfolding unitv_def by simp
lemma unit_same [simp]: "i\<in>I \<Longrightarrow> unitv(I,i)`i=u1" by (simp add: unit_at)
lemma unit_away [simp]: "\<lbrakk>i\<in>I; i\<noteq>j\<rbrakk> \<Longrightarrow> unitv(I,j)`i=z0" by (simp add: unit_at)
lemma vp_at [simp]: "i\<in>I \<Longrightarrow> vplus(I,x,y)`i=x`i+\<^sub>ky`i" unfolding vplus_def by simp
lemma vd_at [simp]: "i\<in>I \<Longrightarrow> vdiff(I,x,y)`i=x`i-\<^sub>ky`i" unfolding vdiff_def by simp
lemma vm_at [simp]: "i\<in>I \<Longrightarrow> vscale(I,a,x)`i=a*\<^sub>kx`i" unfolding vscale_def by simp

lemma null_ok [simp]: "nullv(I)\<in>I -> K" unfolding nullv_def by (rule lam_type, simp)
lemma unit_ok [simp]: "unitv(I,j)\<in>I -> K" unfolding unitv_def by (rule lam_type, auto)
lemma vp_ok [simp]: "\<lbrakk>x\<in>I -> K; y\<in>I -> K\<rbrakk> \<Longrightarrow> vplus(I,x,y)\<in>I -> K"
  unfolding vplus_def by (rule lam_type, rule kadd, rule v_at, assumption+, rule v_at, assumption+)
lemma vd_ok [simp]: "\<lbrakk>x\<in>I -> K; y\<in>I -> K\<rbrakk> \<Longrightarrow> vdiff(I,x,y)\<in>I -> K"
  unfolding vdiff_def by (rule lam_type, rule ksub, rule v_at, assumption+, rule v_at, assumption+)
lemma vm_ok [simp]: "\<lbrakk>a\<in>K; x\<in>I -> K\<rbrakk> \<Longrightarrow> vscale(I,a,x)\<in>I -> K"
  unfolding vscale_def by (rule lam_type, rule kmul, assumption, rule v_at, assumption+)

lemma vs_in: "vsupp(I,x) \<subseteq> I" unfolding vsupp_def by blast
lemma vs_has: "i\<in>vsupp(I,x) \<longleftrightarrow> i\<in>I \<and> x`i\<noteq>z0" unfolding vsupp_def by blast
lemma vz_eq:
  "x\<in>I -> K \<Longrightarrow> (x=nullv(I) \<longleftrightarrow> (\<forall>i\<in>I. x`i=z0))"
  by (rule iffI, simp, rule fun_extension[OF _ null_ok], assumption, simp)
lemma vs_empty: "x\<in>I -> K \<Longrightarrow> (vsupp(I,x)=0 \<longleftrightarrow> x=nullv(I))"
  unfolding vsupp_def by (subst vz_eq, assumption, blast)
lemma vs_null [simp]: "vsupp(I,nullv(I))=0" by (simp add: vs_empty)
lemma vs_unit: "x\<in>I \<Longrightarrow> vsupp(I,unitv(I,x))={x}" unfolding vsupp_def by (auto simp add: unit_at)

lemma vs_diff:
  assumes x: "x\<in>I -> K" and y: "y\<in>I -> K"
  shows "vsupp(I,vdiff(I,x,y))={i\<in>I. x`i\<noteq>y`i}"
  unfolding vsupp_def by (rule equalityI, auto simp add: v_at[OF x] v_at[OF y])
lemma vs_diff_sub: "vsupp(I,vdiff(I,x,y))\<subseteq>vsupp(I,x)\<union>vsupp(I,y)"
  proof (rule subsetI, rule ccontr)
    fix i assume h: "i\<in>vsupp(I,vdiff(I,x,y))" and n: "i\<notin>vsupp(I,x)\<union>vsupp(I,y)"
    have i: "i\<in>I" using h vs_in by blast
    have x: "x`i=z0" and y: "y`i=z0" using i n unfolding vsupp_def by blast+
    show False using h by (simp add: vsupp_def i x y)
  qed
lemma vs_plus_sub: "vsupp(I,vplus(I,x,y))\<subseteq>vsupp(I,x)\<union>vsupp(I,y)"
  proof (rule subsetI, rule ccontr)
    fix i assume h: "i\<in>vsupp(I,vplus(I,x,y))" and n: "i\<notin>vsupp(I,x)\<union>vsupp(I,y)"
    have i: "i\<in>I" using h vs_in by blast
    have x: "x`i=z0" and y: "y`i=z0" using i n unfolding vsupp_def by blast+
    show False using h by (simp add: vsupp_def i x y)
  qed
lemma vs_scale_sub: "a\<in>K \<Longrightarrow> vsupp(I,vscale(I,a,x))\<subseteq>vsupp(I,x)"
  proof (rule subsetI, rule ccontr)
    fix i assume a: "a\<in>K" and h: "i\<in>vsupp(I,vscale(I,a,x))" and n: "i\<notin>vsupp(I,x)"
    have i: "i\<in>I" using h vs_in by blast
    have x: "x`i=z0" using i n unfolding vsupp_def by blast
    show False using h by (simp add: vsupp_def a i x)
  qed



lemma sv_fun: "x\<in>smallv(I) \<Longrightarrow> x\<in>I -> K" unfolding smallv_def by blast
lemma sv_fin: "x\<in>smallv(I) \<Longrightarrow> Finite(vsupp(I,x))" unfolding smallv_def by blast
lemma sv_on: "x\<in>smallv(I) \<Longrightarrow> vsupp(I,x)\<in>Fin(I)" by (rule Finite_Fin[OF sv_fin vs_in], assumption)
lemma sv_null [simp]: "nullv(I)\<in>smallv(I)" unfolding smallv_def by simp
lemma sv_unit: "j\<in>I \<Longrightarrow> unitv(I,j)\<in>smallv(I)" unfolding smallv_def by (simp add: vs_unit)
lemma sv_p: "\<lbrakk>x\<in>smallv(I); y\<in>smallv(I)\<rbrakk> \<Longrightarrow> vplus(I,x,y)\<in>smallv(I)"
  unfolding smallv_def by (rule CollectI, rule vp_ok, blast+, rule subset_Finite[OF vs_plus_sub], rule Finite_Un, blast+)
lemma sv_d: "\<lbrakk>x\<in>smallv(I); y\<in>smallv(I)\<rbrakk> \<Longrightarrow> vdiff(I,x,y)\<in>smallv(I)"
  unfolding smallv_def by (rule CollectI, rule vd_ok, blast+, rule subset_Finite[OF vs_diff_sub], rule Finite_Un, blast+)
lemma sv_m: "\<lbrakk>a\<in>K; x\<in>smallv(I)\<rbrakk> \<Longrightarrow> vscale(I,a,x)\<in>smallv(I)"
  unfolding smallv_def by (rule CollectI, rule vm_ok, assumption, blast, rule subset_Finite[OF vs_scale_sub], assumption, blast)

lemma vd_self [simp]:
  assumes v0: "x\<in>I -> K"
  shows "vdiff(I,x,x)=nullv(I)"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v_at[OF v0] )

lemma vd_null [simp]:
  assumes v0: "x\<in>I -> K"
  shows "vdiff(I,x,nullv(I))=x"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v_at[OF v0] )

lemma vp_null [simp]:
  assumes v0: "x\<in>I -> K"
  shows "vplus(I,x,nullv(I))=x"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v_at[OF v0] )

lemma vp_0 [simp]:
  assumes v0: "x\<in>I -> K"
  shows "vplus(I,nullv(I),x)=x"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v_at[OF v0] )

lemma vd_inv [simp]:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K"
  shows "vdiff(I,x,vdiff(I,x,y))=y"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v_at[OF v0] v_at[OF v1] )

lemma vp_restore [simp]:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K"
  shows "vplus(I,vdiff(I,x,y),y)=x"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v_at[OF v0] v_at[OF v1] )

lemma vp_left_restore [simp]:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K"
  shows "vplus(I,y,vdiff(I,x,y))=x"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v_at[OF v0] v_at[OF v1] )

lemma vd_restore [simp]:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K"
  shows "vdiff(I,vplus(I,x,y),y)=x"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v_at[OF v0] v_at[OF v1] )

lemma vd_sub [simp]:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K" and v2: "u\<in>I -> K"
  shows "vdiff(I,vdiff(I,x,u),vdiff(I,y,u))=vdiff(I,x,y)"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v2 v_at[OF v0] v_at[OF v1] v_at[OF v2] )

lemma vd_exchange:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K" and v2: "u\<in>I -> K" and v3: "v\<in>I -> K"
  shows "vdiff(I,vdiff(I,x,y),vdiff(I,u,v))=vdiff(I,vdiff(I,x,u),vdiff(I,y,v))"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v2 v3 v_at[OF v0] v_at[OF v1] v_at[OF v2] v_at[OF v3] ks_exchange)

lemma vd_add:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K" and v2: "u\<in>I -> K" and v3: "v\<in>I -> K"
  shows "vdiff(I,vplus(I,x,y),vplus(I,u,v))=vplus(I,vdiff(I,x,u),vdiff(I,y,v))"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v2 v3 v_at[OF v0] v_at[OF v1] v_at[OF v2] v_at[OF v3] ks_add)

lemma vp_sym:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K"
  shows "vplus(I,x,y)=vplus(I,y,x)"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v_at[OF v0] v_at[OF v1] ka_sym)

lemma vp_assoc:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K" and v2: "u\<in>I -> K"
  shows "vplus(I,vplus(I,x,y),u)=vplus(I,x,vplus(I,y,u))"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v2 v_at[OF v0] v_at[OF v1] v_at[OF v2] ka_assoc)

lemma vm_null [simp]:
  assumes v0: "a\<in>K"
  shows "vscale(I,a,nullv(I))=nullv(I)"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0  )

lemma vm_scale0 [simp]:
  assumes v0: "x\<in>I -> K"
  shows "vscale(I,z0,x)=nullv(I)"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v_at[OF v0] )

lemma vm_scale1 [simp]:
  assumes v0: "x\<in>I -> K"
  shows "vscale(I,u1,x)=x"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v_at[OF v0] )

lemma vm_diff:
  assumes v0: "x\<in>I -> K" and v1: "y\<in>I -> K" and v2: "a\<in>K"
  shows "vscale(I,a,vdiff(I,x,y))=vdiff(I,vscale(I,a,x),vscale(I,a,y))"
  by (rule fun_extension[where A=I and B="\<lambda>_. K" and D="\<lambda>_. K"], simp_all add: v0 v1 v2 v_at[OF v0] v_at[OF v1] km_sub)


lemma vd_zero:
  assumes x: "x\<in>I -> K" and y: "y\<in>I -> K"
  shows "vdiff(I,x,y)=nullv(I) \<longleftrightarrow> x=y"
proof
  assume z: "vdiff(I,x,y)=nullv(I)"
  have "x=vplus(I,vdiff(I,x,y),y)" by (simp add: x y)
  also have "...=y" by (simp only: z vp_0[OF y])
  finally show "x=y" .
next
  assume "x=y"
  thus "vdiff(I,x,y)=nullv(I)" by (simp add: y)
qed

lemma vd_move:
  assumes x: "x\<in>I -> K" and y: "y\<in>I -> K" and u: "u\<in>I -> K" and v: "v\<in>I -> K"
    and eq: "vdiff(I,x,y)=vdiff(I,u,v)"
  shows "vdiff(I,x,u)=vdiff(I,y,v)"
proof -
  have "vdiff(I,vdiff(I,x,u),vdiff(I,y,v))=nullv(I)"
    by (simp only: vd_exchange[OF x u y v] eq vd_self[OF vd_ok[OF u v]])
  thus ?thesis by (simp only: vd_zero[OF vd_ok[OF x u] vd_ok[OF y v]])
qed

lemma vz_away:
  assumes s: "vsupp(I,x)\<subseteq>S" and j: "j\<in>I" and n: "j\<notin>S"
  shows "x`j=z0"
  using s j n unfolding vsupp_def by blast

lemma vs_drop:
  assumes s: "vsupp(I,x)\<subseteq>cons(j,S)" and q: "j\<in>I" and t: "x\<in>I -> K"
  shows "vsupp(I,vdiff(I,x,vscale(I,x`j,unitv(I,j))))\<subseteq>S"
proof (rule subsetI)
  fix i assume m: "i\<in>vsupp(I,vdiff(I,x,vscale(I,x`j,unitv(I,j))))"
  have i: "i\<in>I" using vs_in m by blast
  have ne: "x`i\<noteq>vscale(I,x`j,unitv(I,j))`i" using m vs_diff[OF t vm_ok[OF v_at[OF t q] unit_ok]] by auto
  have ij: "i\<noteq>j" using ne q by (auto simp add: v_at[OF t])
  have "x`i\<noteq>z0" using ne by (simp add: ij i v_at[OF t q])
  with i s ij show "i\<in>S" unfolding vsupp_def by blast
qed

end

end
