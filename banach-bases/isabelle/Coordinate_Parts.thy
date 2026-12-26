theory Coordinate_Parts
 imports Finite_Coordinates
begin

context word_field
begin

definition vpart :: "[i,i,i]\<Rightarrow>i" where
  "vpart(B,S,w) \<equiv> (\<lambda>b\<in>B. if b\<in>S then w`b else z0)"

lemma part_at: "b\<in>B \<Longrightarrow> vpart(B,S,w)`b=(if b\<in>S then w`b else z0)"
  unfolding vpart_def by simp
lemma part_in [simp]: "\<lbrakk>b\<in>B; b\<in>S\<rbrakk> \<Longrightarrow> vpart(B,S,w)`b=w`b" by (simp add: part_at)
lemma part_out [simp]: "\<lbrakk>b\<in>B; b\<notin>S\<rbrakk> \<Longrightarrow> vpart(B,S,w)`b=z0" by (simp add: part_at)
lemma part_supp: "vsupp(B,vpart(B,S,w))=vsupp(B,w)\<inter>S" unfolding vsupp_def by (auto simp add: part_at)

lemma part_fun:
  assumes t: "w\<in>B -> K"
  shows "vpart(B,S,w)\<in>B -> K" unfolding vpart_def by (rule lam_type, auto intro: v_at[OF t])

lemma part_sv:
  "w\<in>smallv(B) \<Longrightarrow> vpart(B,S,w)\<in>smallv(B)"
  by (unfold smallv_def, rule CollectI, rule part_fun, blast, subst part_supp, rule subset_Finite[OF Int_lower1], blast)

lemma part_diff:
  assumes x: "x\<in>smallv(B)" and y: "y\<in>smallv(B)"
  shows "vpart(B,S,vdiff(B,x,y))=vdiff(B,vpart(B,S,x),vpart(B,S,y))"
  by (rule fun_extension[OF sv_fun[OF part_sv[OF sv_d[OF x y]]]
       sv_fun[OF sv_d[OF part_sv[OF x] part_sv[OF y]]]], auto simp add: part_at)

lemma part_rest:
  assumes w: "w\<in>smallv(B)"
  shows "vsupp(B,vdiff(B,w,vpart(B,S,w)))=vsupp(B,w)-S"
  by (subst vs_diff[OF sv_fun[OF w] sv_fun[OF part_sv[OF w]]], unfold vsupp_def, auto simp add: part_at)

lemma part_null:
  assumes w: "w\<in>smallv(B)" and s: "vsupp(B,w)\<inter>S=0"
  shows "vpart(B,S,w)=nullv(B)"
  by (rule iffD1[OF vs_empty[OF sv_fun[OF part_sv[OF w]]]], subst part_supp, rule s)

definition vproject :: "[i,i,i,i]\<Rightarrow>i" where
  "vproject(B,j,S,v) \<equiv> converse(j)`vpart(B,S,j`v)"

lemma vproject_in:
  "\<lbrakk>coordinates(I,V,B,j); v\<in>V\<rbrakk> \<Longrightarrow> vproject(B,j,S,v)\<in>V"
  unfolding vproject_def by (rule cc_syn, assumption, rule part_sv, rule cc_val, assumption+)

lemma vproject_diff:
  assumes c: "coordinates(I,V,B,j)" and v: "v\<in>V" and w: "w\<in>V"
  shows "vproject(B,j,S,vdiff(I,v,w))=vdiff(I,vproject(B,j,S,v),vproject(B,j,S,w))"
  unfolding vproject_def by (simp only: vl_d[OF cc_lin[OF c] v w] part_diff[OF cc_val[OF c v] cc_val[OF c w]]
       cc_back_d[OF c part_sv[OF cc_val[OF c v]] part_sv[OF cc_val[OF c w]]])

lemma vproject_null:
  assumes c: "coordinates(I,V,B,j)" and v: "v\<in>V" and d: "vsupp(B,j`v)\<inter>S=0"
  shows "vproject(B,j,S,v)=nullv(I)"
  unfolding vproject_def by (simp only: part_null[OF cc_val[OF c v] d] cc_back_zero[OF c])

lemma vproject_remainder:
  assumes c: "coordinates(I,V,B,j)" and v: "v\<in>V"
  shows "vsupp(B,j`vdiff(I,v,vproject(B,j,S,v)))=vsupp(B,j`v)-S"
  by (subst vl_d[OF cc_lin[OF c] v vproject_in[OF c v]], unfold vproject_def,
      subst cc_right[OF c part_sv[OF cc_val[OF c v]]], rule part_rest[OF cc_val[OF c v]])



lemma cc_same_at:
  assumes c: "coordinates(I,V,B,j)" and i: "i\<in>I" and k: "k\<in>I" and w: "w\<in>smallv(B)"
    and same: "\<And>b. b\<in>vsupp(B,w) \<Longrightarrow> converse(j)`unitv(B,b)`i=converse(j)`unitv(B,b)`k"
  shows "converse(j)`w`i=converse(j)`w`k"
proof -
  have claim: "\<And>S w. \<lbrakk>S\<in>Fin(B); w\<in>smallv(B); vsupp(B,w)\<subseteq>S;
      \<And>b. b\<in>S \<Longrightarrow> converse(j)`unitv(B,b)`i=converse(j)`unitv(B,b)`k\<rbrakk>
      \<Longrightarrow> converse(j)`w`i=converse(j)`w`k"
  proof -
    fix S w assume s: "S\<in>Fin(B)" and v: "w\<in>smallv(B)" and l: "vsupp(B,w)\<subseteq>S"
      and a: "\<And>b. b\<in>S \<Longrightarrow> converse(j)`unitv(B,b)`i=converse(j)`unitv(B,b)`k"
    show "converse(j)`w`i=converse(j)`w`k" using s v l a
    proof (induct S arbitrary: w rule: Fin_induct)
      case 0
      have eq: "w=nullv(B)" by (rule iffD1[OF vs_empty[OF sv_fun[OF "0.prems"(1)]]], use "0.prems"(2) in blast)
      show ?case by (simp only: eq cc_back_zero[OF c] null_at[OF i] null_at[OF k])
    next
      case (cons b S)
      note b=cons.hyps(1) and ih=cons.hyps(4) and v=cons.prems(1) and t=sv_fun[OF v]
      note a=v_at[OF t b] and u=sv_unit[OF b]
      let ?d="vscale(B,w`b,unitv(B,b))"
      note d=sv_m[OF a u]
      have sub: "vsupp(B,vdiff(B,w,?d))\<subseteq>S" by (rule vs_drop[OF cons.prems(2) b t])
      have z: "converse(j)`vdiff(B,w,?d)`i=converse(j)`vdiff(B,w,?d)`k"
        by (rule ih[OF sv_d[OF v d] sub], rule cons.prems(3), blast)
      have h: "converse(j)`unitv(B,b)`i=converse(j)`unitv(B,b)`k" by (rule cons.prems(3), simp)
      have restore: "converse(j)`w=vplus(I,converse(j)`vdiff(B,w,?d),converse(j)`?d)"
        by (subst cc_back_p[OF c sv_d[OF v d] d, symmetric], subst vp_restore[OF t sv_fun[OF d]], rule refl)
      have s: "converse(j)`?d`i=converse(j)`?d`k"
        by (simp only: cc_back_m[OF c a u] vm_at[OF i] vm_at[OF k] h)
      show ?case by (subst restore, subst restore, simp only: vp_at[OF i] vp_at[OF k] z s)
    qed
  qed
  show ?thesis by (rule claim[OF sv_on[OF w] w subset_refl], rule same, assumption)
qed

lemma vproject_agrees:
  assumes c: "coordinates(I,V,B,j)" and v: "v\<in>V" and i: "i\<in>I" and k: "k\<in>I"
    and e: "\<And>b. b\<in>vsupp(B,j`v)-S \<Longrightarrow> converse(j)`unitv(B,b)`i=converse(j)`unitv(B,b)`k"
  shows "vproject(B,j,S,v)`i-\<^sub>kvproject(B,j,S,v)`k=v`i-\<^sub>kv`k"
proof -
  let ?u="vproject(B,j,S,v)"
  let ?d="vdiff(I,v,?u)"
  note m=cc_sb[OF c] and p=vproject_in[OF c v] and t=sb_d[OF m v p]
  have a: "\<And>b. b\<in>vsupp(B,j`?d) \<Longrightarrow> converse(j)`unitv(B,b)`i=converse(j)`unitv(B,b)`k"
    by (rule e, subst vproject_remainder[OF c v, symmetric], assumption)
  have q: "?d`i=?d`k" using cc_same_at[OF c i k cc_val[OF c t] a] by (simp only: cc_rec[OF c t])
  show ?thesis by (rule sym, rule ks_move[OF v_at[OF sb_fun[OF m v] i] v_at[OF sb_fun[OF m p] i]
       v_at[OF sb_fun[OF m v] k] v_at[OF sb_fun[OF m p] k]], use q in \<open>simp only: vd_at[OF i] vd_at[OF k]\<close>)
qed

end

end
