theory Space_Reduction
 imports Block_Readings Test_Matrices Ordinal_Select
begin

context word_field
begin
section \<open>The reduction to three families of function spaces\<close>

theorem balanced_transversals:
  assumes p: "power_selection" and b: "balance_spaces" and w: "wo_set(A)"
  shows "block_choice(Pow(A))"
proof (unfold block_choice_def, intro allI impI)
  fix L assume l: "separate_blocks(Pow(A),L)"
  obtain V T e where v: "free_on(Pow(A),V)" and d: "balances(Pow(A),L,V)" and f: "classified(Pow(A),T,e,V)"
    using mp[OF mp[OF spec[OF spec[OF b[unfolded balance_spaces_def], of A], of L] w] l] by blast
  obtain B j where c: "coordinates(Pow(A),V,B,j)" using v unfolding free_on_def by blast
  obtain s where s: "word_selector(B,K,s)" using classified_selector[OF p w c f] by blast
  obtain r where r: "well_ord(T,r)" using f unfolding classified_def wo_set_def by blast
  obtain q where q: "well_ord(tests(A),q)" using wo_tests[OF w] unfolding wo_set_def by blast
  interpret block_readings K z0 u1 plusK multK negK A L V B j T e r q s
    by (unfold_locales, rule l, rule c, rule d, rule f, rule r, rule q, rule s)
  show "\<exists>f. f\<in>(\<Prod>C\<in>L. C)" by (rule simultaneous_pins)
qed

theorem function_spaces_wellorder:
  assumes slot: "slot_spaces"
    and mask: "\<And>X D. \<exists>V. mask_host(X,D,V) \<and> free_on(X\<times>D,V)"
    and bal: "balance_spaces"
  shows "\<forall>Y. wo_set(Y)"
proof -
  have p: "power_selection" by (rule power_from_masks[OF slot_selection[OF slot] mask])
  have h: "\<And>A. wo_set(A) \<Longrightarrow> block_choice(Pow(A))" by (rule balanced_transversals[OF p bal], assumption)
  have a: "\<And>i. Ord(i) \<Longrightarrow> wo_set(Pow(i))" by (rule power_from_blocks[OF h wo_ord], assumption)
  show ?thesis by (rule allI, rule power_wellorder[OF a])
qed

theorem function_spaces_choice:
  assumes slot: "slot_spaces"
    and mask: "\<And>X D. \<exists>V. mask_host(X,D,V) \<and> free_on(X\<times>D,V)"
    and bal: "balance_spaces"
  shows "\<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule every_set_wellordered_choice[OF function_spaces_wellorder[OF slot mask bal]])


end

end
