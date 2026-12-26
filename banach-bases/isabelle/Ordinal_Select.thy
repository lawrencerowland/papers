theory Ordinal_Select
 imports Slot_Decode
begin

section \<open>Transport across a bijection of address sets\<close>

definition pulled :: "[i,i,i]\<Rightarrow>i" where "pulled(I,p,f) \<equiv> (\<lambda>i\<in>I. f`(p`i))"
lemma pulled_at: "i\<in>I \<Longrightarrow> pulled(I,p,f)`i=f`(p`i)" unfolding pulled_def by simp
lemma pulled_ok: "\<lbrakk>p\<in>I -> J; f\<in>J -> D\<rbrakk> \<Longrightarrow> pulled(I,p,f)\<in>I -> D"
  unfolding pulled_def by (rule lam_type, rule apply_type, assumption, rule apply_type, assumption+)

lemma pulled_finite:
  assumes p: "p\<in>inj(I,J)" and e: "Finite(mismatch(J,f,g))"
  shows "Finite(mismatch(I,pulled(I,p,f),pulled(I,p,g)))"
proof -
  have sub: "mismatch(I,pulled(I,p,f),pulled(I,p,g))\<subseteq>{converse(p)`x. x\<in>mismatch(J,f,g)}"
  proof (unfold mismatch_def, rule subsetI, erule CollectE)
    fix i assume i: "i\<in>I" and n: "pulled(I,p,f)`i\<noteq>pulled(I,p,g)`i"
    have m: "p`i\<in>{x\<in>J. f`x\<noteq>g`x}" by (rule CollectI, rule apply_type[OF inj_is_fun[OF p] i],
        use n in \<open>simp add: pulled_at[OF i]\<close>)
    show "i\<in>{converse(p)`x. x\<in>{x\<in>J. f`x\<noteq>g`x}}" by (rule RepFun_eqI[where a="p`i"],
      rule left_inverse[OF p i, symmetric], rule m)
  qed
  show ?thesis by (rule subset_Finite[OF sub Finite_RepFun[OF e]])
qed

lemma pulled_inverse:
  assumes p: "p\<in>bij(I,J)" and f: "f\<in>I -> D"
  shows "pulled(I,p,pulled(J,converse(p),f))=f"
proof (rule fun_extension[OF pulled_ok[OF bij_is_fun[OF p] pulled_ok[OF bij_is_fun[OF bij_converse_bij[OF p]] f]] f])
  fix i assume i: "i\<in>I"
  show "pulled(I,p,pulled(J,converse(p),f))`i=f`i" by (simp only: pulled_at[OF i]
     pulled_at[OF apply_type[OF bij_is_fun[OF p] i]] left_inverse[OF bij_is_inj[OF p] i])
qed

theorem transport_selector:
  assumes p: "p\<in>bij(I,J)" and s: "word_selector(J,D,s)"
  shows "\<exists>t. word_selector(I,D,t)"
proof -
  let ?F="\<lambda>f. pulled(J,converse(p),f)"
  let ?T="\<lambda>f. pulled(I,p,s`?F(f))"
  note q=bij_converse_bij[OF p] and ft=pulled_ok[OF bij_is_fun[OF q]]
  have near: "\<And>f. f\<in>I -> D \<Longrightarrow> ?T(f)\<in>chart(I,D,f)"
  proof -
    fix f assume f: "f\<in>I -> D"
    have a: "s`?F(f)\<in>chart(J,D,?F(f))" by (rule selector_close[OF s ft[OF f]])
    have b: "Finite(mismatch(J,?F(f),s`?F(f)))" using a unfolding chart_def by blast
    have c: "Finite(mismatch(I,f,?T(f)))" using pulled_finite[OF bij_is_inj[OF p] b]
      by (simp only: pulled_inverse[OF p f])
    show "?T(f)\<in>chart(I,D,f)" unfolding chart_def
      by (rule CollectI, rule pulled_ok[OF bij_is_fun[OF p] chart_word[OF a]], rule c)
  qed
  have const: "\<And>f g. \<lbrakk>f\<in>I -> D; g\<in>I -> D; Finite(mismatch(I,f,g))\<rbrakk> \<Longrightarrow> ?T(f)=?T(g)"
  proof -
    fix f g assume f: "f\<in>I -> D" and g: "g\<in>I -> D" and d: "Finite(mismatch(I,f,g))"
    show "?T(f)=?T(g)" by (simp only: selector_agree[OF s ft[OF f] ft[OF g] pulled_finite[OF bij_is_inj[OF q] d]])
  qed
  show ?thesis by (rule exI, rule make_selector[where F="?T", OF near const])
qed

context word_field
begin

theorem ordinal_select:
  assumes hosts: "slot_spaces" and m: "Ord(M)" and a: "a\<in>A"
  shows "\<exists>s. word_selector(M,A,s)"
proof -
  obtain W where w: "\<forall>N J. Ord(N) \<longrightarrow> Ord(J) \<longrightarrow> (\<exists>V. slot_space(N,J,A,W,V) \<and> free_on(N\<times>J\<times>A,V))"
    using spec[OF hosts[unfolded slot_spaces_def], of A] by blast
  let ?Y="A -> K"
  let ?J="wide(M,W,?Y)"
  obtain V where h: "slot_space(M,?J,A,W,V)" and v: "free_on(M\<times>?J\<times>A,V)"
    using mp[OF mp[OF spec[OF spec[OF w, of M], of "?J"] m] wide_ord] by blast
  obtain B j where c: "coordinates(M\<times>?J\<times>A,V,B,j)" using v unfolding free_on_def by blast
  let ?S="\<lambda>i g w. vsupp(B,j`put(M,?J,A,i,g,w))"
  let ?F="\<lambda>i g b. channel(A,converse(j)`unitv(B,b),i,g)"
  have s: "\<And>i g w. \<lbrakk>i\<in>M; g\<in>?J; w\<in>W\<rbrakk> \<Longrightarrow> ?S(i,g,w)\<in>Fin(B)"
    by (rule sv_on[OF cc_val[OF c]], use h in \<open>unfold slot_space_def, blast\<close>)
  have f: "\<And>i g b. \<lbrakk>i\<in>M; g\<in>?J; b\<in>B\<rbrakk> \<Longrightarrow> ?F(i,g,b)\<in>?Y"
    by (unfold channel_def, rule lam_type, rule v_at[OF sb_fun[OF cc_sb[OF c] cc_one[OF c]] triple_at], assumption+)
  obtain P where p: "aligned(M,W,?J,?S,?F,P)"
    using align_slots[where S="?S" and F="?F" and Y="?Y" and W=W, OF m s f] by blast
  interpret slotted K z0 u1 plusK multK negK M ?J A W V B j P
    by (unfold_locales, rule m, rule h, rule c, rule p)
  show ?thesis by (rule slotted_selects[OF a])
qed

theorem slot_selection:
  assumes hosts: "slot_spaces"
  shows "ordered_selection"
proof (unfold ordered_selection_def, intro allI impI)
  fix I A assume i: "wo_set(I)" and a: "A\<noteq>0"
  obtain r where r: "well_ord(I,r)" using i unfolding wo_set_def by blast
  obtain z where z: "z\<in>A" using a by blast
  obtain s where s: "word_selector(ordertype(I,r),A,s)"
    using ordinal_select[OF hosts Ord_ordertype[OF r] z] by blast
  show "\<exists>t. word_selector(I,A,t)" by (rule transport_selector[OF ordermap_bij[OF r] s])
qed

end

end
