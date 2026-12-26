theory Few_Slots
 imports Stage_Buckets
begin

context slotted
begin
section \<open>Changing finitely many selected slots\<close>

definition tied :: "[i,i,i]\<Rightarrow>o" where
  "tied(v,w,S) \<equiv> \<forall>i\<in>M. \<forall>g\<in>J. (i\<notin>S \<or> g\<noteq>leftslot(i)) \<longrightarrow> channel(A,v,i,g)=channel(A,w,i,g)"

definition nearby :: "[i,i]\<Rightarrow>o" where
  "nearby(v,w) \<equiv> (\<exists>S\<in>Fin(M). tied(v,w,S))"

lemma tied_at: "\<lbrakk>tied(v,w,S); i\<in>M; g\<in>J; i\<notin>S \<or> g\<noteq>leftslot(i)\<rbrakk> \<Longrightarrow> channel(A,v,i,g)=channel(A,w,i,g)"
  unfolding tied_def by blast
lemma tied_empty:
  assumes v: "v\<in>V" and w: "w\<in>V" and t: "tied(v,w,0)"
  shows "v=w"
  by (rule ch_injective[OF vf[OF v] vf[OF w]], rule tied_at[OF t], assumption+, simp)

lemma nearby_refl: "nearby(v,v)" unfolding nearby_def tied_def by (rule bexI[where x=0], simp_all)
lemma nearby_sym: "nearby(v,w) \<Longrightarrow> nearby(w,v)" unfolding nearby_def tied_def by (elim bexE, rule bexI, auto)
lemma nearby_trans:
  assumes a: "nearby(v,w)" and b: "nearby(w,u)"
  shows "nearby(v,u)"
proof -
  obtain S where s: "S\<in>Fin(M)" and x: "tied(v,w,S)" using a unfolding nearby_def by blast
  obtain T where t: "T\<in>Fin(M)" and y: "tied(w,u,T)" using b unfolding nearby_def by blast
  have "tied(v,u,S\<union>T)"
    unfolding tied_def by (intro ballI impI, rule trans[OF tied_at[OF x] tied_at[OF y]], auto)
  thus ?thesis unfolding nearby_def using Fin_UnI[OF s t] by blast
qed

lemma nearby_set:
  assumes v: "v\<in>V" and h: "h\<in>M" and w: "w\<in>W"
  shows "nearby(v,vdiff(grid,v,setslot(h,w)))"
proof -
  have "tied(v,vdiff(grid,v,setslot(h,w)),{h})"
  proof (unfold tied_def, intro ballI impI)
    fix i g assume i: "i\<in>M" and g: "g\<in>J" and t: "i\<notin>{h} \<or> g\<noteq>leftslot(i)"
    have off: "\<not>(i=h \<and> g=leftslot(h))" using t by auto
    show "channel(A,v,i,g)=channel(A,vdiff(grid,v,setslot(h,w)),i,g)"
      by (simp only: ch_diff[OF i g] ch_put_off[OF i g off] vd_null[OF wf[OF ch_w[OF i g v]]])
  qed
  thus ?thesis unfolding nearby_def by (rule bexI, simp add: h)
qed

lemma tied_difference:
  assumes v: "v\<in>V" and w: "w\<in>V" and e: "tied(v,w,S)"
  shows "tied(vdiff(grid,v,w),nullv(grid),S)"
  unfolding tied_def
  by (intro ballI impI, subst ch_diff, assumption+, subst tied_at[OF e], assumption+,
      subst vd_self, rule wf, rule ch_w[OF _ _ w], assumption+, subst ch_null, assumption+, rule refl)

lemma tied_peel:
  assumes h: "h\<in>M" and v: "v\<in>V" and e: "tied(v,nullv(grid),cons(h,S))"
  shows "tied(vdiff(grid,v,setslot(h,readslot(v,h))),nullv(grid),S)"
proof (unfold tied_def, intro ballI impI)
  fix i g assume i: "i\<in>M" and g: "g\<in>J" and t: "i\<notin>S \<or> g\<noteq>leftslot(i)"
  let ?w="readslot(v,h)"
  note l=slot_l[OF h] and ch=ch_w[OF h l v]
  show "channel(A,vdiff(grid,v,setslot(h,?w)),i,g)=channel(A,nullv(grid),i,g)"
  proof (cases "i=h \<and> g=leftslot(h)")
    case True
    then have a: "i=h" and b: "g=leftslot(h)" by auto
    show ?thesis by (simp only: a b ch_diff[OF h l] ch_put_same[OF h l wf[OF ch]]
        vd_self[OF wf[OF ch]] ch_null[OF h l])
  next
    case False
    have n: "i\<notin>cons(h,S) \<or> g\<noteq>leftslot(i)" using False t by auto
    show ?thesis by (simp only: ch_diff[OF i g] ch_put_off[OF i g False]
          vd_null[OF null_ok] tied_at[OF e i g n] ch_null[OF i g])
  qed
qed



lemma defect_zero: "i\<in>M \<Longrightarrow> defect(nullv(grid),i)=nullv(A)"
  by (rule defect_miss[OF _ sb_zero[OF vsub]], assumption, simp add: cc_zero[OF coords])

lemma setslot_top:
  assumes h: "h\<in>M" and i: "i\<in>M" and hi: "h\<in>succ(i)" and w: "w\<in>W"
  shows "defect(setslot(h,w),i)=readslot(setslot(h,w),i)"
proof (cases "h=i")
  case True
  show ?thesis by (simp only: True defect_set[OF i w] ch_put_same[OF i slot_l[OF i] wf[OF w]])
next
  case False
  then have a: "h\<in>i" and b: "\<not>(i=h \<and> leftslot(i)=leftslot(h))" using hi by auto
  show ?thesis by (simp only: defect_above[OF i h a w] ch_put_off[OF i slot_l[OF i] b])
qed

lemma defect_top:
  assumes i: "i\<in>M" and s: "S\<in>Fin(M)" and sub: "S\<subseteq>succ(i)"
    and v: "v\<in>V" and t: "tied(v,nullv(grid),S)"
  shows "defect(v,i)=readslot(v,i)" using s sub v t
proof (induct S arbitrary: v rule: Fin_induct)
  case 0
  have e: "v=nullv(grid)" by (rule tied_empty[OF "0.prems"(2) sb_zero[OF vsub] "0.prems"(3)])
  show ?case by (simp only: e defect_zero[OF i] ch_null[OF i slot_l[OF i]])
next
  case (cons h S)
  note h=cons.hyps(1) and ih=cons.hyps(4) and v=cons.prems(2) and t=cons.prems(3)
  have sub: "S\<subseteq>succ(i)" and hi: "h\<in>succ(i)" using cons.prems(1) by auto
  let ?d="setslot(h,readslot(v,h))"
  note w=ch_w[OF h slot_l[OF h] v] and d=setslot_v[OF h w] and l=slot_l[OF i]
  note dv=wf[OF defect_in[OF i v]] and dd=wf[OF defect_in[OF i d]]
    and rv=wf[OF ch_w[OF i l v]] and rd=wf[OF ch_w[OF i l d]]
  have eq: "vdiff(A,defect(v,i),defect(?d,i))=vdiff(A,readslot(v,i),readslot(?d,i))"
    by (subst defect_diff[OF i v d, symmetric], subst ch_diff[OF i l, symmetric],
        rule ih[OF sub sb_d[OF vsub v d] tied_peel[OF h v t]])
  have q: "vdiff(A,defect(v,i),readslot(v,i))=vdiff(A,defect(?d,i),readslot(?d,i))"
    by (rule vd_move[OF dv dd rv rd eq])
  show ?case by (rule iffD1[OF vd_zero[OF dv rv]], subst q, subst setslot_top[OF h i hi w], rule vd_self[OF rd])
qed

lemma nearby_clean_unique:
  assumes v: "v\<in>V" and w: "w\<in>V" and z: "defects(v)=0" and y: "defects(w)=0" and a: "nearby(v,w)"
  shows "v=w"
proof -
  obtain S where s: "S\<in>Fin(M)" and t: "tied(v,w,S)" using a unfolding nearby_def by blast
  let ?u="vdiff(grid,v,w)"
  let ?T="{i\<in>S. readslot(?u,i)\<noteq>nullv(A)}"
  note u=sb_d[OF vsub v w] and d=tied_difference[OF v w t]
  have sub: "?T\<subseteq>S" by blast
  have f: "?T\<in>Fin(M)" by (rule Fin_subset[OF sub s])
  have tt: "tied(?u,nullv(grid),?T)"
  proof (unfold tied_def, intro ballI impI)
    fix i g assume i: "i\<in>M" and g: "g\<in>J" and p: "i\<notin>?T \<or> g\<noteq>leftslot(i)"
    show "channel(A,?u,i,g)=channel(A,nullv(grid),i,g)"
    proof (cases "i\<notin>S \<or> g\<noteq>leftslot(i)")
      case True
      show ?thesis by (rule tied_at[OF d i g True])
    next
      case False
      then have q: "readslot(?u,i)=nullv(A)" and h: "g=leftslot(i)" using p by auto
      show ?thesis by (subst ch_null[OF i g], subst h, rule q)
    qed
  qed
  have e: "?T=0"
  proof (rule ccontr)
    assume ne: "?T\<noteq>0"
    obtain i where ii: "i\<in>?T" and bound: "?T\<subseteq>succ(i)" using largest_elt[OF stages f ne] by (blast 9)
    note i=subsetD[OF FinD[OF f] ii]
    have "readslot(?u,i)=nullv(A)"
      by (subst defect_top[OF i f bound u tt, symmetric], subst defect_diff[OF i v w],
          simp only: defects_zero[OF z i] defects_zero[OF y i] vd_self[OF null_ok])
    with ii show False by blast
  qed
  show ?thesis by (rule iffD1[OF vd_zero[OF vf[OF v] vf[OF w]]], rule tied_empty[OF u sb_zero[OF vsub]],
      subst e[symmetric], rule tt)
qed

end

end
