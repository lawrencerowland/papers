theory Function_Choice
 imports Block_Points Bounded_Space Space_Reduction
begin

context real_field
begin

section \<open>Hamel bases for real Banach function spaces suffice\<close>

theorem has_kernels:
  assumes h: "function_bases"
  shows "balance_spaces"
proof (unfold balance_spaces_def, intro allI impI)
  fix A L assume w: "wo_set(A)" and l: "separate_blocks(Pow(A),L)"
  interpret u: block_space K z0 u1 plusK multK negK leK "Pow(A)" L by (unfold_locales, rule l)
  have b: "free_on(Pow(A),u.kernel)" by (rule function_free[OF h u.kernel_banach])
  show "\<exists>V T e. free_on(Pow(A),V) \<and> balances(Pow(A),L,V) \<and> classified(Pow(A),T,e,V)"
    by (rule exI[where x="u.kernel"], rule exI[where x=digits], rule exI[where x=field_code],
        rule conjI[OF b conjI[OF u.kernel_balances u.kernel_classified]])
qed

theorem function_bases_wellorder:
  assumes h: "function_bases"
  shows "\<forall>Y. wo_set(Y)"
  by (rule function_spaces_wellorder[OF has_slots[OF h] has_masks[OF h] has_kernels[OF h]])

theorem function_bases_choice:
  assumes h: "function_bases"
  shows "\<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule every_set_wellordered_choice[OF function_bases_wellorder[OF h]])


end

end
