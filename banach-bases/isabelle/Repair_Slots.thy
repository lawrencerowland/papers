theory Repair_Slots
 imports Few_Slots Descending_Repair
begin

context slotted
begin
section \<open>A canonical representative by descending repair\<close>

definition slot_height :: "i\<Rightarrow>i" where
  "slot_height(v) \<equiv> \<Union>i\<in>defects(v). succ(i)"

lemma repair_bound:
  assumes v: "v\<in>V" and b: "b\<in>M" and s: "defects(v)\<subseteq>succ(b)"
  shows "defects(vdiff(grid,v,setslot(b,defect(v,b))))\<subseteq>b"
proof (rule subsetI)
  let ?w="defect(v,b)"
  note w=defect_in[OF b v] and d=setslot_v[OF b w]
  fix i assume iv: "i\<in>defects(vdiff(grid,v,setslot(b,?w)))"
  have i: "i\<in>M" and nz: "defect(vdiff(grid,v,setslot(b,?w)),i)\<noteq>nullv(A)" using iv unfolding defects_def by blast+
  have ne: "i\<noteq>b"
  proof
    assume eq: "i=b"
    have "defect(vdiff(grid,v,setslot(b,?w)),i)=nullv(A)"
      by (simp only: eq defect_diff[OF b v d] defect_set[OF b w] vd_self[OF wf[OF w]])
    with nz show False by contradiction
  qed
  show "i\<in>b"
  proof (rule ccontr)
    assume n: "i\<notin>b"
    have l: "b\<in>i" using Ord_linear[OF Ord_in_Ord[OF stages i] Ord_in_Ord[OF stages b]] n ne by auto
    have off: "i\<notin>defects(v)" using s n ne by auto
    have z: "defect(v,i)=nullv(A)" using off i unfolding defects_def by blast
    have "defect(vdiff(grid,v,setslot(b,?w)),i)=nullv(A)"
      by (simp only: defect_diff[OF i v d] defect_above[OF i b l w] z vd_self[OF null_ok])
    with nz show False by contradiction
  qed
qed

lemma repair_smaller:
  assumes v: "v\<in>V" and top: "b\<in>defects(v)" and s: "defects(v)\<subseteq>succ(b)"
  shows "slot_height(vdiff(grid,v,setslot(b,defect(v,b))))\<in>slot_height(v)"
proof -
  let ?u="vdiff(grid,v,setslot(b,defect(v,b)))"
  note b=subsetD[OF defects_sub top] and o=Ord_in_Ord[OF stages b]
  have d: "defects(?u)\<subseteq>b" by (rule repair_bound[OF v b s])
  have sub: "slot_height(?u)\<subseteq>b" unfolding slot_height_def using d OrdmemD[OF _ o] by (blast 8)
  have f: "Ord(slot_height(?u))"
    unfolding slot_height_def by (rule Ord_UN, rule Ord_succ, rule Ord_in_Ord[OF o], rule subsetD[OF d], assumption)
  have low: "slot_height(?u)\<in>succ(b)" using Ord_linear[OF f o] sub by (blast dest: mem_irrefl)
  show ?thesis unfolding slot_height_def by (rule UN_I[OF top], rule low[unfolded slot_height_def])
qed

lemma repaired:
  assumes v: "v\<in>V"
  shows "\<exists>u\<in>V. nearby(v,u) \<and> defects(u)=0"
proof (rule rank_induct_set[where k=slot_height and P="\<lambda>v. \<exists>u\<in>V. nearby(v,u) \<and> defects(u)=0", OF v])
  fix x assume x: "x\<in>V" and ih: "\<And>y. \<lbrakk>y\<in>V; slot_height(y)\<in>slot_height(x)\<rbrakk> \<Longrightarrow> \<exists>u\<in>V. nearby(y,u) \<and> defects(u)=0"
  show "\<exists>u\<in>V. nearby(x,u) \<and> defects(u)=0"
  proof (cases "defects(x)=0")
    case True
    show ?thesis by (rule bexI[where x=x], rule conjI[OF nearby_refl True], rule x)
  next
    case False
    obtain b where top: "b\<in>defects(x)" and bound: "defects(x)\<subseteq>succ(b)"
      using largest_elt[OF stages defects_fin[OF x] False] by blast
    note b=subsetD[OF defects_sub top] and w=defect_in[OF b x]
    let ?y="vdiff(grid,x,setslot(b,defect(x,b)))"
    have y: "?y\<in>V" by (rule sb_d[OF vsub x setslot_v[OF b w]])
    obtain u where u: "u\<in>V" and t: "nearby(?y,u)" and d: "defects(u)=0"
      using ih[OF y repair_smaller[OF x top bound]] by blast
    show ?thesis by (rule bexI[where x=u], rule conjI[OF nearby_trans[OF nearby_set[OF x b w] t] d], rule u)
  qed
qed

definition repair :: "i\<Rightarrow>i" where
  "repair(v) \<equiv> THE w. w\<in>V \<and> nearby(v,w) \<and> defects(w)=0"

lemma repair_law:
  assumes v: "v\<in>V"
  shows "repair(v)\<in>V \<and> nearby(v,repair(v)) \<and> defects(repair(v))=0"
proof -
  obtain w where w: "w\<in>V" and a: "nearby(v,w)" and d: "defects(w)=0" using repaired[OF v] by blast
  have e: "repair(v)=w" unfolding repair_def by (rule the_equality,
    rule conjI[OF w conjI[OF a d]], elim conjE,
    rule nearby_clean_unique[OF _ w _ d nearby_trans[OF _ a]], assumption+, rule nearby_sym, assumption)
  show ?thesis by (simp add: e w a d)
qed

lemma repair_ignores:
  assumes v: "v\<in>V" and w: "w\<in>V" and t: "nearby(v,w)"
  shows "repair(v)=repair(w)"
proof -
  note a=repair_law[OF v] and b=repair_law[OF w]
  have d: "nearby(repair(v),repair(w))" by (rule nearby_trans[OF nearby_sym[OF conjunct1[OF conjunct2[OF a]]]
      nearby_trans[OF t conjunct1[OF conjunct2[OF b]]]])
  show ?thesis by (rule nearby_clean_unique[OF conjunct1[OF a] conjunct1[OF b] conjunct2[OF conjunct2[OF a]]
      conjunct2[OF conjunct2[OF b]] d])
qed


end

end
