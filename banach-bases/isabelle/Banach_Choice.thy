theory Banach_Choice
 imports Function_Choice Abstract_Banach
begin

context real_field
begin

section \<open>Choice from unordered Hamel bases\<close>

theorem Banach_bases_wellorder_all_sets:
  "banach_bases \<Longrightarrow> \<forall>Y. wo_set(Y)"
  by (rule function_bases_wellorder[OF abstract_to_function_bases], assumption)

theorem Banach_bases_imply_AC:
  "banach_bases \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule every_set_wellordered_choice[OF Banach_bases_wellorder_all_sets], assumption)

lemma wellorder_bases:
  assumes b: "banach_bases"
  shows "well_orderable_bases"
proof (unfold well_orderable_bases_def, intro allI impI)
  fix V o P R N assume v: "banach(V,o,P,R,N)"
  obtain B where t: "hamel(V,o,P,R,B)" using bases_spec[OF b v] by blast
  obtain r where r: "well_ord(B,r)" using spec[OF Banach_bases_wellorder_all_sets[OF b], of B] unfolding wo_set_def by blast
  show "\<exists>D r. hamel(V,o,P,R,D) \<and> well_ord(D,r)"
    by (rule exI[where x=B], rule exI[where x=r], rule conjI[OF t r])
qed

text \<open>Howard and Tachtsis, 2017, question (h).\<close>

theorem Howard_Tachtsis_h:
  "linearly_orderable_bases \<Longrightarrow> well_orderable_bases"
  by (rule wellorder_bases[OF ordered_implies_bases], assumption)

theorem unordered_iff_well_orderable:
  "banach_bases \<longleftrightarrow> well_orderable_bases"
  by (rule iffI, rule wellorder_bases, assumption, rule ordered_implies_bases[OF wo_implies_ordered], assumption)

theorem linearly_orderable_implies_AC:
  "linearly_orderable_bases \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule Banach_bases_imply_AC[OF ordered_implies_bases], assumption)


end

end
