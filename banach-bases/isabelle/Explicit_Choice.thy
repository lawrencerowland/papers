theory Explicit_Choice
 imports Equivalence
begin

section \<open>The implication and equivalence in the vocabulary of Isabelle ZF\<close>

context real_field
begin

lemmas equivalence_without_abbreviations=Banach_equivalence[unfolded
  bases_infinite_def banach_def vector_structure_def finitely_spanned_def hamel_def
  normed_def completeV_def cauchyV_def tendsV_def late_def vsubtraction_def lessK_def
  mag_def combine_def smallv_def vsupp_def tally_def tally_ok_def]

lemmas choice_without_abbreviations=Banach_bases_imply_AC[unfolded
  banach_bases_def banach_def vector_structure_def finite_dimension_def hamel_def
  normed_def completeV_def cauchyV_def tendsV_def late_def vsubtraction_def lessK_def
  mag_def combine_def smallv_def vsupp_def tally_def tally_ok_def]

end

context ordered_coefficients
begin

lemma with_suprema:
  assumes d: "\<forall>S. boundedK(S) \<longrightarrow> (\<exists>a. least_upper(S,a))"
  shows "real_field(K,z0,u1,plusK,multK,negK,leK)"
  by (unfold_locales, rule mp[OF spec[OF d]], assumption)

lemmas complete_ordered=with_suprema[unfolded boundedK_def least_upper_def upperK_def]

end

lemmas explicit_Banach_equivalence=real_field.equivalence_without_abbreviations[OF ordered_coefficients.complete_ordered,
    unfolded ordered_coefficients_def word_field_def ordered_coefficients_axioms_def]

lemmas explicit_Banach_choice=real_field.choice_without_abbreviations[OF ordered_coefficients.complete_ordered,
    unfolded ordered_coefficients_def word_field_def ordered_coefficients_axioms_def]

end
