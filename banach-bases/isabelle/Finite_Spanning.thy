theory Finite_Spanning
 imports Ordered_Span
begin

context word_field
begin

section \<open>Finite generation and finite dimension agree in ZF\<close>

definition finitely_spanned :: "[i,i,i,i]\<Rightarrow>o" where
  "finitely_spanned(V,o,P,R) \<equiv> (\<exists>A. Finite(A) \<and> A\<subseteq>V \<and>
    (\<forall>x\<in>V. \<exists>c\<in>smallv(A). combine(V,o,P,R,c,vsupp(A,c))=x))"

lemma finite_generation:
  assumes v: "vector_structure(V,o,P,R)"
  shows "finite_dimension(V,o,P,R) \<longleftrightarrow> finitely_spanned(V,o,P,R)"
proof
  assume a: "finite_dimension(V,o,P,R)"
  obtain A where a: "Finite(A)" and h: "hamel(V,o,P,R,A)" using a unfolding finite_dimension_def by blast
  show "finitely_spanned(V,o,P,R)" unfolding finitely_spanned_def
    apply (rule exI[where x=A])
    apply (rule conjI[OF a])
    apply (rule conjI[OF conjunct1[OF h[unfolded hamel_def]]])
    apply (rule ballI)
    using conjunct2[OF h[unfolded hamel_def]] apply blast
    done
next
  assume g: "finitely_spanned(V,o,P,R)"
  interpret d: vector_ops K z0 u1 plusK multK negK V o P R by (unfold_locales, rule v)
  obtain A where a: "Finite(A)" and s: "A\<subseteq>V" and h: "\<forall>x\<in>V. \<exists>c\<in>smallv(A). d.expansion(A,c)=x"
    using g unfolding finitely_spanned_def by blast
  have p: "V\<subseteq>d.spanned(A)" using h unfolding d.spanned_def by blast
  obtain r where r: "well_ord(A,r)" using Finite_imp_well_ord[OF a] by blast
  show "finite_dimension(V,o,P,R)" unfolding finite_dimension_def
    by (rule exI, rule conjI[OF subset_Finite[OF d.retained_sub a] d.retained_basis[OF s r p]])
qed

lemma basis_of_wellordered:
  assumes v: "vector_structure(V,o,P,R)" and w: "wo_set(V)"
  shows "\<exists>B. hamel(V,o,P,R,B)"
proof -
  interpret d: vector_ops K z0 u1 plusK multK negK V o P R by (unfold_locales, rule v)
  obtain r where r: "well_ord(V,r)" using w unfolding wo_set_def by blast
  show ?thesis by (rule exI, rule d.retained_basis[OF subset_refl r d.span_sub[OF subset_refl]])
qed


end

end
