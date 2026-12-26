theory Finite_Coordinates
 imports Point_Space
begin

context word_field
begin

section \<open>Subspaces of a product and their finite linear coordinates\<close>

definition subspace :: "[i,i]\<Rightarrow>o" where
  "subspace(I,V) \<equiv> V\<subseteq>I -> K \<and> nullv(I)\<in>V \<and>
     (\<forall>x\<in>V. \<forall>y\<in>V. vplus(I,x,y)\<in>V \<and> vdiff(I,x,y)\<in>V) \<and>
     (\<forall>a\<in>K. \<forall>x\<in>V. vscale(I,a,x)\<in>V)"

definition vlinear :: "[i,i,i,i,i]\<Rightarrow>o" where
  "vlinear(I,V,J,W,f) \<equiv> f\<in>V -> W \<and>
    (\<forall>x\<in>V. \<forall>y\<in>V. f`vplus(I,x,y)=vplus(J,f`x,f`y) \<and> f`vdiff(I,x,y)=vdiff(J,f`x,f`y)) \<and>
    (\<forall>a\<in>K. \<forall>x\<in>V. f`vscale(I,a,x)=vscale(J,a,f`x))"

text \<open>A basis is specified by the linear isomorphism taking a vector
to its unique finite coefficient word. The actual basis vectors are
the inverse images of the unit words. No order on B is included.\<close>

definition coordinates :: "[i,i,i,i]\<Rightarrow>o" where
  "coordinates(I,V,B,j) \<equiv> subspace(I,V) \<and> vlinear(I,V,B,smallv(B),j) \<and> j\<in>bij(V,smallv(B))"

definition free_on :: "[i,i]\<Rightarrow>o" where
  "free_on(I,V) \<equiv> \<exists>B j. coordinates(I,V,B,j)"

lemma sb_sub: "subspace(I,V) \<Longrightarrow> V\<subseteq>I -> K" unfolding subspace_def by blast
lemma sb_fun: "\<lbrakk>subspace(I,V); v\<in>V\<rbrakk> \<Longrightarrow> v\<in>I -> K" by (rule subsetD[OF sb_sub], assumption+)
lemma sb_zero: "subspace(I,V) \<Longrightarrow> nullv(I)\<in>V" unfolding subspace_def by blast
lemma sb_p: "\<lbrakk>subspace(I,V); x\<in>V; y\<in>V\<rbrakk> \<Longrightarrow> vplus(I,x,y)\<in>V" unfolding subspace_def by blast
lemma sb_d: "\<lbrakk>subspace(I,V); x\<in>V; y\<in>V\<rbrakk> \<Longrightarrow> vdiff(I,x,y)\<in>V" unfolding subspace_def by blast
lemma sb_m: "\<lbrakk>subspace(I,V); a\<in>K; x\<in>V\<rbrakk> \<Longrightarrow> vscale(I,a,x)\<in>V" unfolding subspace_def by blast

lemma sb_small: "subspace(I,smallv(I))"
  unfolding subspace_def by (intro conjI subsetI ballI, rule sv_fun, assumption, rule sv_null,
     rule sv_p, assumption+, rule sv_d, assumption+, rule sv_m, assumption+)

lemma vl_map: "vlinear(I,V,J,W,f) \<Longrightarrow> f\<in>V -> W" unfolding vlinear_def by blast
lemma vl_val: "\<lbrakk>vlinear(I,V,J,W,f); x\<in>V\<rbrakk> \<Longrightarrow> f`x\<in>W" by (rule apply_type[OF vl_map], assumption+)
lemma vl_p: "\<lbrakk>vlinear(I,V,J,W,f); x\<in>V; y\<in>V\<rbrakk> \<Longrightarrow> f`vplus(I,x,y)=vplus(J,f`x,f`y)"
  unfolding vlinear_def by blast
lemma vl_d: "\<lbrakk>vlinear(I,V,J,W,f); x\<in>V; y\<in>V\<rbrakk> \<Longrightarrow> f`vdiff(I,x,y)=vdiff(J,f`x,f`y)"
  unfolding vlinear_def by blast
lemma vl_m: "\<lbrakk>vlinear(I,V,J,W,f); a\<in>K; x\<in>V\<rbrakk> \<Longrightarrow> f`vscale(I,a,x)=vscale(J,a,f`x)"
  unfolding vlinear_def by blast
lemma vl_zero:
  assumes v: "subspace(I,V)" and w: "subspace(J,W)" and l: "vlinear(I,V,J,W,f)"
  shows "f`nullv(I)=nullv(J)"
  using vl_d[OF l sb_zero[OF v] sb_zero[OF v]]
  by (simp only: vd_self[OF null_ok] vd_self[OF sb_fun[OF w vl_val[OF l sb_zero[OF v]]]])

lemma cc_sb: "coordinates(I,V,B,j) \<Longrightarrow> subspace(I,V)" unfolding coordinates_def by blast
lemma cc_lin: "coordinates(I,V,B,j) \<Longrightarrow> vlinear(I,V,B,smallv(B),j)" unfolding coordinates_def by blast
lemma cc_bij: "coordinates(I,V,B,j) \<Longrightarrow> j\<in>bij(V,smallv(B))" unfolding coordinates_def by blast
lemma cc_val: "\<lbrakk>coordinates(I,V,B,j); x\<in>V\<rbrakk> \<Longrightarrow> j`x\<in>smallv(B)" by (rule vl_val[OF cc_lin], assumption+)
lemma cc_rec: "\<lbrakk>coordinates(I,V,B,j); x\<in>V\<rbrakk> \<Longrightarrow> converse(j)`(j`x)=x"
  by (rule left_inverse[OF bij_is_inj[OF cc_bij]], assumption+)
lemma cc_right: "\<lbrakk>coordinates(I,V,B,j); a\<in>smallv(B)\<rbrakk> \<Longrightarrow> j`(converse(j)`a)=a"
  by (rule right_inverse_bij[OF cc_bij], assumption+)
lemma cc_syn: "\<lbrakk>coordinates(I,V,B,j); a\<in>smallv(B)\<rbrakk> \<Longrightarrow> converse(j)`a\<in>V"
  by (rule apply_type[OF bij_is_fun[OF bij_converse_bij[OF cc_bij]]], assumption+)
lemma cc_one: "\<lbrakk>coordinates(I,V,B,j); b\<in>B\<rbrakk> \<Longrightarrow> converse(j)`unitv(B,b)\<in>V"
  by (rule cc_syn, assumption, rule sv_unit, assumption)



lemma cc_back_p:
  assumes c: "coordinates(I,V,B,j)" and x: "x\<in>smallv(B)" and y: "y\<in>smallv(B)"
  shows "converse(j)`vplus(B,x,y)=vplus(I,converse(j)`x,converse(j)`y)"
proof -
  note u=cc_syn[OF c x] and v=cc_syn[OF c y]
  let ?w="vplus(I,converse(j)`x,converse(j)`y)"
  have "converse(j)`vplus(B,x,y)=converse(j)`(j`?w)"
    by (simp only: vl_p[OF cc_lin[OF c] u v] cc_right[OF c x] cc_right[OF c y])
  also have "...=?w" by (rule cc_rec[OF c sb_p[OF cc_sb[OF c] u v]])
  finally show ?thesis .
qed

lemma cc_back_d:
  assumes c: "coordinates(I,V,B,j)" and x: "x\<in>smallv(B)" and y: "y\<in>smallv(B)"
  shows "converse(j)`vdiff(B,x,y)=vdiff(I,converse(j)`x,converse(j)`y)"
proof -
  note u=cc_syn[OF c x] and v=cc_syn[OF c y]
  let ?w="vdiff(I,converse(j)`x,converse(j)`y)"
  have "converse(j)`vdiff(B,x,y)=converse(j)`(j`?w)"
    by (simp only: vl_d[OF cc_lin[OF c] u v] cc_right[OF c x] cc_right[OF c y])
  also have "...=?w" by (rule cc_rec[OF c sb_d[OF cc_sb[OF c] u v]])
  finally show ?thesis .
qed

lemma cc_back_m:
  assumes c: "coordinates(I,V,B,j)" and x: "x\<in>K" and y: "y\<in>smallv(B)"
  shows "converse(j)`vscale(B,x,y)=vscale(I,x,converse(j)`y)"
proof -
  note u=x and v=cc_syn[OF c y]
  let ?w="vscale(I,x,converse(j)`y)"
  have "converse(j)`vscale(B,x,y)=converse(j)`(j`?w)"
    by (simp only: vl_m[OF cc_lin[OF c] u v] cc_right[OF c y])
  also have "...=?w" by (rule cc_rec[OF c sb_m[OF cc_sb[OF c] u v]])
  finally show ?thesis .
qed

lemma cc_inv:
  assumes c: "coordinates(I,V,B,j)"
  shows "vlinear(B,smallv(B),I,V,converse(j))"
  unfolding vlinear_def
  by (intro conjI ballI, rule bij_is_fun[OF bij_converse_bij[OF cc_bij[OF c]]],
      rule cc_back_p[OF c], assumption+, rule cc_back_d[OF c], assumption+, rule cc_back_m[OF c], assumption+)

lemma cc_zero:
  "coordinates(I,V,B,j) \<Longrightarrow> j`nullv(I)=nullv(B)"
  by (rule vl_zero[OF cc_sb sb_small cc_lin], assumption+)

lemma cc_back_zero:
  "coordinates(I,V,B,j) \<Longrightarrow> converse(j)`nullv(B)=nullv(I)"
  by (rule vl_zero[OF sb_small cc_sb cc_inv], assumption+)

lemma cc_unit_inj:
  assumes c: "coordinates(I,V,B,j)"
  shows "(\<lambda>b\<in>B. converse(j)`unitv(B,b))\<in>inj(B,V)"
proof (rule lam_injective[where d="\<lambda>v. \<Union>vsupp(B,j`v)"])
  fix b assume b: "b\<in>B"
  show "converse(j)`unitv(B,b)\<in>V" by (rule cc_one[OF c b])
next
  fix b assume b: "b\<in>B"
  show "\<Union>vsupp(B,j`(converse(j)`unitv(B,b)))=b" by (simp add: cc_right[OF c sv_unit[OF b]] vs_unit b)
qed

lemma cc_zero_at:
  assumes c: "coordinates(I,V,B,j)" and i: "i\<in>I" and w: "w\<in>smallv(B)"
    and zero: "\<And>b. b\<in>vsupp(B,w) \<Longrightarrow> converse(j)`unitv(B,b)`i=z0"
  shows "converse(j)`w`i=z0"
proof -
  have claim: "\<And>S w. \<lbrakk>S\<in>Fin(B); w\<in>smallv(B); vsupp(B,w)\<subseteq>S;
      \<And>b. b\<in>S \<Longrightarrow> converse(j)`unitv(B,b)`i=z0\<rbrakk> \<Longrightarrow> converse(j)`w`i=z0"
  proof -
    fix S w assume s: "S\<in>Fin(B)" and v: "w\<in>smallv(B)" and l: "vsupp(B,w)\<subseteq>S"
      and a: "\<And>b. b\<in>S \<Longrightarrow> converse(j)`unitv(B,b)`i=z0"
    show "converse(j)`w`i=z0" using s v l a
    proof (induct S arbitrary: w rule: Fin_induct)
      case 0
      have eq: "w=nullv(B)" by (rule iffD1[OF vs_empty[OF sv_fun[OF "0.prems"(1)]]], use "0.prems"(2) in blast)
      show ?case by (simp only: eq cc_back_zero[OF c] null_at[OF i])
    next
      case (cons b S)
      note b=cons.hyps(1) and ih=cons.hyps(4) and v=cons.prems(1) and t=sv_fun[OF v]
      note a=v_at[OF t b] and u=sv_unit[OF b]
      let ?d="vscale(B,w`b,unitv(B,b))"
      note d=sv_m[OF a u]
      have sub: "vsupp(B,vdiff(B,w,?d))\<subseteq>S" by (rule vs_drop[OF cons.prems(2) b t])
      have z: "converse(j)`vdiff(B,w,?d)`i=z0" by (rule ih[OF sv_d[OF v d] sub], rule cons.prems(3), blast)
      have h: "converse(j)`unitv(B,b)`i=z0" by (rule cons.prems(3), simp)
      have p: "converse(j)`w`i\<in>K" by (rule v_at[OF sb_fun[OF cc_sb[OF c] cc_syn[OF c v]] i])
      show ?case using z by (simp only: cc_back_d[OF c v d] cc_back_m[OF c a u] vd_at[OF i] vm_at[OF i]
            h km_zero[OF a] ks_0[OF p])
    qed
  qed
  show ?thesis by (rule claim[OF sv_on[OF w] w subset_refl], rule zero, assumption)
qed

end

end
