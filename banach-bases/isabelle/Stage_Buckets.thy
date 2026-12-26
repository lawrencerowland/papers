theory Stage_Buckets
 imports Slot_Spaces Finite_Codes
begin

section \<open>Assign each coordinate to its first stage of use\<close>

locale slotted = word_field +
  fixes M J A W V B j P :: i
  assumes stages: "Ord(M)"
    and host: "slot_space(M,J,A,W,V)"
    and coords: "coordinates(M\<times>J\<times>A,V,B,j)"
    and pairs: "aligned(M,W,J,\<lambda>h g w. vsupp(B,j`put(M,J,A,h,g,w)),
       \<lambda>i g b. channel(A,converse(j)`unitv(B,b),i,g),P)"
begin

abbreviation grid where "grid \<equiv> M\<times>J\<times>A"
abbreviation leftslot where "leftslot(i) \<equiv> fst(P`i)"
abbreviation rightslot where "rightslot(i) \<equiv> snd(P`i)"
abbreviation readslot where "readslot(v,i) \<equiv> channel(A,v,i,leftslot(i))"
abbreviation setslot where "setslot(i,w) \<equiv> put(M,J,A,i,leftslot(i),w)"

lemma slot_map: "P\<in>M -> J\<times>J" by (rule al_map[OF pairs])
lemma slot_l: "i\<in>M \<Longrightarrow> leftslot(i)\<in>J" by (rule fst_type[OF apply_type[OF slot_map]], assumption)
lemma slot_r: "i\<in>M \<Longrightarrow> rightslot(i)\<in>J" by (rule snd_type[OF apply_type[OF slot_map]], assumption)
lemma slot_lr: "i\<in>M \<Longrightarrow> leftslot(i)\<noteq>rightslot(i)" by (rule al_distinct[OF pairs], assumption)
lemma wsub: "subspace(A,W)" using host unfolding slot_space_def by blast
lemma vsub: "subspace(grid,V)" by (rule cc_sb[OF coords])
lemmas wf = sb_fun[OF wsub]
lemmas vf = sb_fun[OF vsub]
lemma ch_w: "\<lbrakk>i\<in>M; g\<in>J; v\<in>V\<rbrakk> \<Longrightarrow> channel(A,v,i,g)\<in>W" using host unfolding slot_space_def by blast
lemma setslot_v: "\<lbrakk>i\<in>M; w\<in>W\<rbrakk> \<Longrightarrow> setslot(i,w)\<in>V"
  using host slot_l unfolding slot_space_def by blast
lemma ins_v: "f\<in>M -> A \<Longrightarrow> install(M,J,A,P,f)\<in>V" using host slot_map unfolding slot_space_def by blast

definition uses_at :: "i \<Rightarrow> i" where
  "uses_at(i) \<equiv> \<Union>w\<in>W. vsupp(B,j`setslot(i,w))"

definition bucket :: "i \<Rightarrow> i" where
  "bucket(i) \<equiv> uses_at(i)-(\<Union>h\<in>i. uses_at(h))"

lemma at_setslot: "w\<in>W \<Longrightarrow> vsupp(B,j`setslot(i,w))\<subseteq>uses_at(i)" unfolding uses_at_def by blast
lemma occupied: "b\<in>bucket(i) \<Longrightarrow> b\<in>uses_at(i)" unfolding bucket_def by blast
lemma never_later: "\<lbrakk>h\<in>i; b\<in>uses_at(h)\<rbrakk> \<Longrightarrow> b\<notin>bucket(i)" unfolding bucket_def by blast

lemma bucket_unique:
  assumes i: "i\<in>M" and h: "h\<in>M" and x: "b\<in>bucket(i)" and y: "b\<in>bucket(h)"
  shows "i=h"
  using Ord_linear[OF Ord_in_Ord[OF stages i] Ord_in_Ord[OF stages h]] x y
  by (blast dest: occupied never_later)

lemma old_agreement:
  assumes i: "i\<in>M" and w: "w\<in>W" and b: "b\<in>vsupp(B,j`setslot(i,w))-bucket(i)"
  shows "channel(A,converse(j)`unitv(B,b),i,leftslot(i))=channel(A,converse(j)`unitv(B,b),i,rightslot(i))"
proof -
  have "b\<in>(\<Union>h\<in>i. uses_at(h))" using b at_setslot[OF w, of i] unfolding bucket_def by blast
  then obtain h u where h: "h\<in>i" and u: "u\<in>W" and t: "b\<in>vsupp(B,j`setslot(h,u))"
    unfolding uses_at_def by blast
  show ?thesis by (rule al_agree[OF pairs i h u t])
qed


definition defect :: "[i,i] \<Rightarrow> i" where
  "defect(v,i) \<equiv> vdiff(A,readslot(vproject(B,j,bucket(i),v),i),
           channel(A,vproject(B,j,bucket(i),v),i,rightslot(i)))"

lemma defect_in:
  assumes i: "i\<in>M" and v: "v\<in>V"
  shows "defect(v,i)\<in>W"
  unfolding defect_def by (rule sb_d[OF wsub ch_w[OF i slot_l[OF i] vproject_in[OF coords v]]
       ch_w[OF i slot_r[OF i] vproject_in[OF coords v]]])

lemma defect_diff:
  assumes i: "i\<in>M" and v: "v\<in>V" and w: "w\<in>V"
  shows "defect(vdiff(grid,v,w),i)=vdiff(A,defect(v,i),defect(w,i))"
  unfolding defect_def
  by (subst vproject_diff[OF coords v w], subst vproject_diff[OF coords v w],
      subst ch_diff[OF i slot_l[OF i]], subst ch_diff[OF i slot_r[OF i]], rule vd_exchange,
      (rule wf, rule ch_w[OF i], (rule slot_l[OF i] | rule slot_r[OF i]), rule vproject_in[OF coords], (rule v | rule w))+)

lemma defect_miss:
  assumes i: "i\<in>M" and v: "v\<in>V" and e: "vsupp(B,j`v)\<inter>bucket(i)=0"
  shows "defect(v,i)=nullv(A)"
  unfolding defect_def by (simp only: vproject_null[OF coords v e] ch_null[OF i slot_l[OF i]]
     ch_null[OF i slot_r[OF i]] vd_self[OF null_ok])

lemma defect_above:
  assumes i: "i\<in>M" and h: "h\<in>M" and hi: "h\<in>i" and w: "w\<in>W"
  shows "defect(setslot(h,w),i)=nullv(A)"
  by (rule defect_miss[OF i setslot_v[OF h w]], use at_setslot[OF w, of h] never_later[OF hi] in blast)

lemma defect_set:
  assumes i: "i\<in>M" and w: "w\<in>W"
  shows "defect(setslot(i,w),i)=w"
proof -
  note v=setslot_v[OF i w] and l=slot_l[OF i] and r=slot_r[OF i]
  show ?thesis
  proof (rule fun_extension[OF wf[OF defect_in[OF i v]] wf[OF w]])
    fix a assume a: "a\<in>A"
    note il=triple_at[OF i l a] and ir=triple_at[OF i r a]
    have e: "\<And>b. b\<in>vsupp(B,j`setslot(i,w))-bucket(i) \<Longrightarrow>
              converse(j)`unitv(B,b)`\<langle>i,leftslot(i),a\<rangle>=converse(j)`unitv(B,b)`\<langle>i,rightslot(i),a\<rangle>"
    proof -
      fix b assume t: "b\<in>vsupp(B,j`setslot(i,w))-bucket(i)"
      have "channel(A,converse(j)`unitv(B,b),i,leftslot(i))`a=
          channel(A,converse(j)`unitv(B,b),i,rightslot(i))`a" by (simp only: old_agreement[OF i w t])
      thus "converse(j)`unitv(B,b)`\<langle>i,leftslot(i),a\<rangle>=converse(j)`unitv(B,b)`\<langle>i,rightslot(i),a\<rangle>"
        by (simp only: ch_at[OF a])
    qed
    have ne: "rightslot(i)\<noteq>leftslot(i)" using slot_lr[OF i] by auto
    show "defect(setslot(i,w),i)`a=w`a"
      unfolding defect_def by (simp only: vd_at[OF a] ch_at[OF a] vproject_agrees[OF coords v il ir e],
           simp add: put_at i l r a ne v_at[OF wf[OF w] a])
  qed
qed


definition defects :: "i\<Rightarrow>i" where
  "defects(v) \<equiv> {i\<in>M. defect(v,i)\<noteq>nullv(A)}"

lemma defects_sub: "defects(v)\<subseteq>M" unfolding defects_def by blast
lemma defects_zero: "\<lbrakk>defects(v)=0; i\<in>M\<rbrakk> \<Longrightarrow> defect(v,i)=nullv(A)" unfolding defects_def by blast

lemma defects_fin:
  assumes v: "v\<in>V"
  shows "defects(v)\<in>Fin(M)"
proof -
  let ?F="\<lambda>b. THE i. i\<in>M \<and> b\<in>bucket(i)"
  have s: "defects(v)\<subseteq>{?F(b). b\<in>vsupp(B,j`v)}"
  proof (rule subsetI)
    fix i assume e: "i\<in>defects(v)"
    have i: "i\<in>M" and d: "defect(v,i)\<noteq>nullv(A)" using e unfolding defects_def by blast+
    have "vsupp(B,j`v)\<inter>bucket(i)\<noteq>0" using defect_miss[OF i v] d by blast
    then obtain b where b: "b\<in>vsupp(B,j`v)" and t: "b\<in>bucket(i)" by blast
    have eq: "?F(b)=i" by (rule the_equality, rule conjI[OF i t], erule conjE,
          rule bucket_unique[OF _ i _ t], assumption+)
    show "i\<in>{?F(b). b\<in>vsupp(B,j`v)}" by (rule RepFun_eqI[where f="?F", OF eq[symmetric] b])
  qed
  show ?thesis by (rule Finite_Fin[OF subset_Finite[OF s Finite_RepFun[OF sv_fin[OF cc_val[OF coords v]]]] defects_sub])
qed

end

end
