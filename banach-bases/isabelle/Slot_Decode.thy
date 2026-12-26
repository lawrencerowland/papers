theory Slot_Decode
 imports Repair_Slots
begin

lemma make_selector:
  fixes F :: "i\<Rightarrow>i"
  assumes near: "\<And>f. f\<in>I -> A \<Longrightarrow> F(f)\<in>chart(I,A,f)"
    and const: "\<And>f g. \<lbrakk>f\<in>I -> A; g\<in>I -> A; Finite(mismatch(I,f,g))\<rbrakk> \<Longrightarrow> F(f)=F(g)"
  shows "word_selector(I,A,\<lambda>f\<in>I -> A. F(f))"
proof -
  have t: "(\<lambda>f\<in>I -> A. F(f))\<in>(I -> A) -> (I -> A)" by (rule lam_type, rule chart_word[OF near], assumption)
  show ?thesis
  proof (unfold word_selector_def, rule conjI[OF t], rule conjI)
    show "\<forall>x\<in>I -> A. (\<lambda>f\<in>I -> A. F(f))`x\<in>chart(I,A,x)" by (intro ballI, simp add: near)
    show "\<forall>x\<in>I -> A. \<forall>y\<in>chart(I,A,x). (\<lambda>f\<in>I -> A. F(f))`x=(\<lambda>f\<in>I -> A. F(f))`y"
      unfolding chart_def by (intro ballI, elim CollectE, simp add: const)
  qed
qed

context word_field
begin

lemma unit_inj:
  assumes a: "a\<in>A" and b: "b\<in>A" and h: "unitv(A,a)=unitv(A,b)"
  shows "a=b"
proof (rule ccontr)
  assume n: "a\<noteq>b"
  have "unitv(A,a)`a=unitv(A,b)`a" by (simp only: h)
  hence "u1=z0" by (simp only: unit_same[OF a] unit_away[OF a n])
  thus False using k10 by contradiction
qed

definition letter :: "[i,i,i]\<Rightarrow>i" where
  "letter(A,z,w) \<equiv> (if \<exists>a\<in>A. w=unitv(A,a) then (THE a. a\<in>A \<and> w=unitv(A,a)) else z)"

lemma letter_unit:
  assumes a: "a\<in>A"
  shows "letter(A,z,unitv(A,a))=a"
proof -
  have h: "\<exists>b\<in>A. unitv(A,a)=unitv(A,b)" by (rule bexI[OF refl a])
  show ?thesis by (unfold letter_def, subst if_P[OF h], rule the_equality,
      rule conjI[OF a refl], erule conjE, rule unit_inj[OF _ a], assumption, rule sym, assumption)
qed

lemma letter_in:
  assumes z: "z\<in>A"
  shows "letter(A,z,w)\<in>A"
proof (cases "\<exists>a\<in>A. w=unitv(A,a)")
  case True
  then obtain a where a: "a\<in>A" and w: "w=unitv(A,a)" by blast
  show ?thesis by (simp only: w letter_unit[OF a] a)
next
  case False
  show ?thesis by (simp add: letter_def False z)
qed

end

context slotted
begin

abbreviation coded where "coded(f) \<equiv> install(M,J,A,P,f)"
definition corrected :: "[i,i]\<Rightarrow>i" where
  "corrected(z,f) \<equiv> (\<lambda>i\<in>M. letter(A,z,readslot(repair(coded(f)),i)))"

lemma installed:
  assumes i: "i\<in>M"
  shows "readslot(coded(f),i)=unitv(A,f`i)" by (subst ch_install[OF i slot_l[OF i]], simp)

lemma installs_near:
  assumes e: "Finite(mismatch(M,f,g))"
  shows "nearby(coded(f),coded(g))"
proof -
  have sub: "mismatch(M,f,g)\<subseteq>M" unfolding mismatch_def by blast
  have t: "tied(coded(f),coded(g),mismatch(M,f,g))"
    unfolding tied_def mismatch_def by (intro ballI impI, subst ch_install, assumption+,
        subst ch_install, assumption+, auto)
  show ?thesis unfolding nearby_def by (rule bexI[where x="mismatch(M,f,g)"], rule t, rule Finite_Fin[OF e sub])
qed

lemma corrected_close:
  assumes z: "z\<in>A" and f: "f\<in>M -> A"
  shows "corrected(z,f)\<in>chart(M,A,f)"
proof -
  have v: "corrected(z,f)\<in>M -> A" unfolding corrected_def by (rule lam_type, rule letter_in[OF z])
  obtain S where s: "S\<in>Fin(M)" and t: "tied(coded(f),repair(coded(f)),S)"
    using repair_law[OF ins_v[OF f]] unfolding nearby_def by blast
  have sub: "mismatch(M,f,corrected(z,f))\<subseteq>S"
  proof (unfold mismatch_def, rule subsetI, erule CollectE)
    fix i assume i: "i\<in>M" and n: "f`i\<noteq>corrected(z,f)`i"
    show "i\<in>S"
    proof (rule ccontr)
      assume off: "i\<notin>S"
      have "corrected(z,f)`i=f`i"
        unfolding corrected_def by (simp only: beta[OF i] tied_at[OF t i slot_l[OF i] disjI1[OF off], symmetric]
            installed[OF i] letter_unit[OF apply_type[OF f i]])
      with n show False by simp
    qed
  qed
  show ?thesis unfolding chart_def by (rule CollectI, rule v, rule subset_Finite[OF sub Fin_into_Finite[OF s]])
qed

theorem slotted_selects:
  assumes a: "a\<in>A"
  shows "\<exists>s. word_selector(M,A,s)"
proof -
  have c: "\<And>f g. \<lbrakk>f\<in>M -> A; g\<in>M -> A; Finite(mismatch(M,f,g))\<rbrakk> \<Longrightarrow> corrected(a,f)=corrected(a,g)"
  proof -
    fix f g assume f: "f\<in>M -> A" and g: "g\<in>M -> A" and e: "Finite(mismatch(M,f,g))"
    show "corrected(a,f)=corrected(a,g)" unfolding corrected_def
      by (simp only: repair_ignores[OF ins_v[OF f] ins_v[OF g] installs_near[OF e]])
  qed
  show ?thesis by (rule exI, rule make_selector[where F="\<lambda>f. corrected(a,f)", OF corrected_close[OF a] c])
qed

end

end
