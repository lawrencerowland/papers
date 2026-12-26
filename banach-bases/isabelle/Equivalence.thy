theory Equivalence
 imports Banach_Choice Finite_Spanning
begin


section \<open>The reverse implication, with choice as an explicit premise\<close>

lemma choice_yields_wellorder:
  assumes a: "\<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  shows "wo_set(V)"
proof -
  have d: "0\<notin>Pow(V)-{0}" by blast
  obtain f where f: "f\<in>(\<Prod>X\<in>Pow(V)-{0}. X)" using mp[OF spec[OF a] d] by blast
  show ?thesis by (rule wellorder_by_next[where H="\<lambda>i s. f`(V-range(s))"], rule apply_type[OF f], blast)
qed

context real_field
begin

definition bases_infinite :: o where
  "bases_infinite \<equiv> (\<forall>V o P R N. banach(V,o,P,R,N) \<longrightarrow> \<not>finitely_spanned(V,o,P,R) \<longrightarrow>
        (\<exists>B. hamel(V,o,P,R,B)))"

lemma dimension_bridge:
  assumes b: "banach(V,o,P,R,N)"
  shows "finite_dimension(V,o,P,R) \<longleftrightarrow> finitely_spanned(V,o,P,R)"
  by (rule finite_generation[OF conjunct1[OF b[unfolded banach_def]]])

theorem formulation:
  "banach_bases \<longleftrightarrow> bases_infinite"
proof
  assume h: "banach_bases"
  show "bases_infinite"
  proof (unfold bases_infinite_def, intro allI impI)
    fix V o P R N assume b: "banach(V,o,P,R,N)"
    show "\<exists>B. hamel(V,o,P,R,B)" by (rule bases_spec[OF h b])
  qed
next
  assume h: "bases_infinite"
  show "banach_bases"
  proof (unfold banach_bases_def, intro allI impI)
    fix V o P R N assume b: "banach(V,o,P,R,N)" and d: "\<not>finite_dimension(V,o,P,R)"
    have q: "\<not>finitely_spanned(V,o,P,R)" using d unfolding dimension_bridge[OF b] .
    show "\<exists>B. hamel(V,o,P,R,B)" by (rule mp[OF mp[OF five_all[OF h[unfolded bases_infinite_def]] b] q])
  qed
qed

theorem AC_implies_Banach_bases:
  assumes a: "\<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  shows "banach_bases"
proof (unfold banach_bases_def, intro allI impI)
  fix V o P R N assume b: "banach(V,o,P,R,N)"
  show "\<exists>B. hamel(V,o,P,R,B)"
    by (rule basis_of_wellordered[OF conjunct1[OF b[unfolded banach_def]] choice_yields_wellorder[OF a]])
qed

theorem Banach_equivalence:
  "bases_infinite \<longleftrightarrow> (\<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X)))"
  by (unfold formulation[symmetric], rule iffI, rule Banach_bases_imply_AC, assumption, rule AC_implies_Banach_bases, assumption)

theorem Howard_Tachtsis_spanning:
  assumes h: "\<forall>V o P R N. banach(V,o,P,R,N) \<longrightarrow> \<not>finitely_spanned(V,o,P,R) \<longrightarrow>
        (\<exists>B r. hamel(V,o,P,R,B) \<and> tot_ord(B,r))"
  shows "well_orderable_bases"
proof (rule Howard_Tachtsis_h, unfold linearly_orderable_bases_def, intro allI impI)
  fix V o P R N assume b: "banach(V,o,P,R,N)" and d: "\<not>finite_dimension(V,o,P,R)"
  have q: "\<not>finitely_spanned(V,o,P,R)" using d unfolding dimension_bridge[OF b] .
  show "\<exists>B r. hamel(V,o,P,R,B) \<and> tot_ord(B,r)" by (rule mp[OF mp[OF five_all[OF h] b] q])
qed

end

end
