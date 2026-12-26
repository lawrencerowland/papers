theory Eudoxus_Banach
  imports Audit_Banach Real_ZF_1
begin

section \<open>Discharging the field parameter with IsarMathLib's Eudoxus reals\<close>

text \<open>Here A and M are set functions and r is a relation on R.
The construction is from IsarMathLib 1.35.0, theory Real_ZF_1.\<close>

context field1
begin

lemma as_ordered_coefficients:
  "ordered_coefficients(R,TheNeutralElement(R,A),TheNeutralElement(R,M),
      \<lambda>x y. A`\<langle>x,y\<rangle>,\<lambda>x y. M`\<langle>x,y\<rangle>,\<lambda>x. GroupInv(R,A)`x,\<lambda>x y. \<langle>x,y\<rangle>\<in>r)"
proof (unfold_locales)
  show "TheNeutralElement(R,A)\<in>R" "TheNeutralElement(R,M)\<in>R" using Ring_ZF_1_L2 by simp_all
  show "TheNeutralElement(R,M)\<noteq>TheNeutralElement(R,A)" using not_triv by auto
  show "\<And>a b. \<lbrakk>a\<in>R; b\<in>R\<rbrakk> \<Longrightarrow> A`\<langle>a,b\<rangle>\<in>R" using Ring_ZF_1_L4(1) by simp
  show "\<And>a b. \<lbrakk>a\<in>R; b\<in>R\<rbrakk> \<Longrightarrow> M`\<langle>a,b\<rangle>\<in>R" using Ring_ZF_1_L4(3) by simp
  show "\<And>a. a\<in>R \<Longrightarrow> GroupInv(R,A)`a\<in>R" using Ring_ZF_1_L3(1) by simp
  show "\<And>a. a\<in>R \<Longrightarrow> A`\<langle>a,TheNeutralElement(R,A)\<rangle>=a" using Ring_ZF_1_L3(3) by simp
  show "\<And>a b. \<lbrakk>a\<in>R; b\<in>R\<rbrakk> \<Longrightarrow> A`\<langle>a,b\<rangle>=A`\<langle>b,a\<rangle>" using Ring_ZF_1_L4(4) by simp
  show "\<And>a b c. \<lbrakk>a\<in>R; b\<in>R; c\<in>R\<rbrakk> \<Longrightarrow> A`\<langle>A`\<langle>a,b\<rangle>,c\<rangle>=A`\<langle>a,A`\<langle>b,c\<rangle>\<rangle>"
    using Ring_ZF_1_L11(1) by simp
  show "\<And>a. a\<in>R \<Longrightarrow> A`\<langle>a,GroupInv(R,A)`a\<rangle>=TheNeutralElement(R,A)" using Ring_ZF_1_L3(7) by simp
  show "\<And>a. a\<in>R \<Longrightarrow> M`\<langle>a,TheNeutralElement(R,M)\<rangle>=a" using Ring_ZF_1_L3(5) by simp
  show "\<And>a b. \<lbrakk>a\<in>R; b\<in>R\<rbrakk> \<Longrightarrow> M`\<langle>a,b\<rangle>=M`\<langle>b,a\<rangle>" using mult_commute unfolding IsCommutative_def by blast
  show "\<And>a b c. \<lbrakk>a\<in>R; b\<in>R; c\<in>R\<rbrakk> \<Longrightarrow> M`\<langle>M`\<langle>a,b\<rangle>,c\<rangle>=M`\<langle>a,M`\<langle>b,c\<rangle>\<rangle>"
    using Ring_ZF_1_L11(2) by simp
  show "\<And>a. \<lbrakk>a\<in>R; a\<noteq>TheNeutralElement(R,A)\<rbrakk> \<Longrightarrow> \<exists>b\<in>R. M`\<langle>a,b\<rangle>=TheNeutralElement(R,M)"
    using inv_exists by auto
  show "\<And>a b c. \<lbrakk>a\<in>R; b\<in>R; c\<in>R\<rbrakk> \<Longrightarrow> M`\<langle>a,A`\<langle>b,c\<rangle>\<rangle>=A`\<langle>M`\<langle>a,b\<rangle>,M`\<langle>a,c\<rangle>\<rangle>"
    using ring_oper_distr(1) by simp
  show "\<And>a b. \<langle>a,b\<rangle>\<in>r \<Longrightarrow> a\<in>R \<and> b\<in>R" using ordincl by blast
  show "\<And>a. a\<in>R \<Longrightarrow> \<langle>a,a\<rangle>\<in>r" using ring_ord_refl by simp
  show "\<And>a b c. \<lbrakk>\<langle>a,b\<rangle>\<in>r; \<langle>b,c\<rangle>\<in>r\<rbrakk> \<Longrightarrow> \<langle>a,c\<rangle>\<in>r" using ring_ord_transitive by simp
  show "\<And>a b. \<lbrakk>\<langle>a,b\<rangle>\<in>r; \<langle>b,a\<rangle>\<in>r\<rbrakk> \<Longrightarrow> a=b" using linord unfolding IsLinOrder_def antisym_def by blast
  show "\<And>a b. \<lbrakk>a\<in>R; b\<in>R\<rbrakk> \<Longrightarrow> \<langle>a,b\<rangle>\<in>r \<or> \<langle>b,a\<rangle>\<in>r"
    using linord unfolding IsLinOrder_def IsTotal_def by blast
  show "\<And>a b c. \<lbrakk>\<langle>a,b\<rangle>\<in>r; c\<in>R\<rbrakk> \<Longrightarrow> \<langle>A`\<langle>a,c\<rangle>,A`\<langle>b,c\<rangle>\<rangle>\<in>r" using ordgroup by auto
  show "\<And>a b. \<lbrakk>\<langle>TheNeutralElement(R,A),a\<rangle>\<in>r; \<langle>TheNeutralElement(R,A),b\<rangle>\<in>r\<rbrakk> \<Longrightarrow>
        \<langle>TheNeutralElement(R,A),M`\<langle>a,b\<rangle>\<rangle>\<in>r" using OrdRing_ZF_1_L5 by simp
  show "\<langle>TheNeutralElement(R,A),TheNeutralElement(R,M)\<rangle>\<in>r" using ordring_one_is_nonneg by simp
qed

end

lemma use_complete_field:
  assumes m: "IsAmodelOfReals(R,A,M,r)"
  shows "real_field(R,TheNeutralElement(R,A),TheNeutralElement(R,M),
      \<lambda>x y. A`\<langle>x,y\<rangle>,\<lambda>x y. M`\<langle>x,y\<rangle>,\<lambda>x. GroupInv(R,A)`x,\<lambda>x y. \<langle>x,y\<rangle>\<in>r)"
proof -
  note f=OrdField_ZF_1_L2[OF conjunct1[OF m[unfolded IsAmodelOfReals_def]]]
  note l=field1.as_ordered_coefficients[OF f]
  note c=conjunct2[OF m[unfolded IsAmodelOfReals_def]]
  have sub: "r\<subseteq>R\<times>R" using m unfolding IsAmodelOfReals_def IsAnOrdField_def IsAnOrdRing_def by blast
  show ?thesis
  proof (rule ordered_coefficients.complete_ordered[OF l], intro allI impI)
    fix S assume b: "S\<noteq>0 \<and> (\<exists>a. a\<in>R \<and> (\<forall>x\<in>S. \<langle>x,a\<rangle>\<in>r))"
    have d: "IsBoundedAbove(S,r) \<and> S\<noteq>0" using b unfolding IsBoundedAbove_def by blast
    obtain y where y: "y\<in>(\<Inter>x\<in>S. r``{x})" and t: "\<forall>a\<in>(\<Inter>x\<in>S. r``{x}). \<langle>y,a\<rangle>\<in>r"
      using mp[OF spec[OF c[unfolded IsComplete_def]] d] unfolding HasAminimum_def by blast
    have p: "\<forall>x\<in>S. \<langle>x,y\<rangle>\<in>r" using y by (simp only: INT_iff image_singleton_iff, blast)
    obtain x where x: "x\<in>S" using conjunct1[OF b] by blast
    have v: "y\<in>R" by (rule SigmaD2[OF subsetD[OF sub bspec[OF p x]]])
    have q: "\<forall>a\<in>R. a\<in>R \<and> (\<forall>x\<in>S. \<langle>x,a\<rangle>\<in>r) \<longrightarrow> \<langle>y,a\<rangle>\<in>r"
      by (intro ballI impI, rule bspec[OF t], simp only: INT_iff image_singleton_iff, use b in blast)
    show "\<exists>y. (y\<in>R \<and> (\<forall>x\<in>S. \<langle>x,y\<rangle>\<in>r)) \<and> (\<forall>a\<in>R. a\<in>R \<and> (\<forall>x\<in>S. \<langle>x,a\<rangle>\<in>r) \<longrightarrow> \<langle>y,a\<rangle>\<in>r)"
      by (rule exI[where x=y], rule conjI[OF conjI[OF v p] q])
  qed
qed

lemmas eudoxus_real_field=use_complete_field[OF eudoxus_reals_are_reals]

theorem real_Banach_equivalence:
  "real_field.bases_infinite(RealNumbers,TheNeutralElement(RealNumbers,RealAddition),
     TheNeutralElement(RealNumbers,RealMultiplication),\<lambda>x y. RealAddition`\<langle>x,y\<rangle>,
     \<lambda>x y. RealMultiplication`\<langle>x,y\<rangle>,\<lambda>x. GroupInv(RealNumbers,RealAddition)`x,
     \<lambda>x y. \<langle>x,y\<rangle>\<in>OrderOnReals) \<longleftrightarrow> (\<forall>D. 0\<notin>D \<longrightarrow> (\<exists>g. g\<in>(\<Prod>X\<in>D. X)))"
  by (rule real_field.Banach_equivalence[OF eudoxus_real_field])

lemmas real_Howard_Tachtsis_h=real_field.Howard_Tachtsis_spanning[OF eudoxus_real_field]

end
