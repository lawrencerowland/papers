section \<open>The counterexample conditional on its model hypotheses\<close>
theory Dense_Tree imports Outside_Colours Different_Bits
begin

definition demands_work :: "[i,i,i\<Rightarrow>i]\<Rightarrow>o" where
  "demands_work(P,r,d) \<equiv> \<forall>n\<in>nat. (\<forall>p\<in>P. \<exists>q\<in>P. p\<subseteq>q \<and> tall(r,q,n,d)) \<and>
     (\<forall>p\<in>P. \<forall>q\<in>P. tall(r,p,n,d) \<and> p\<subseteq>q \<longrightarrow> tall(r,q,n,d))"

lemma height_demands:
  assumes t: "rooted(T,r,d,J)" and s: "fresh_pair(T,J)"
  shows "demands_work(records(T,r,d,J),r,d)"
proof (unfold demands_work_def, rule ballI, rule conjI)
  fix n assume n: "n\<in>nat"
  show "\<forall>p\<in>records(T,r,d,J). \<exists>q\<in>records(T,r,d,J). p\<subseteq>q \<and> tall(r,q,n,d)"
  proof (rule ballI)
    fix p assume p: "p\<in>records(T,r,d,J)"
    show "\<exists>q\<in>records(T,r,d,J). p\<subseteq>q \<and> tall(r,q,n,d)" by (rule demand_from_palette[OF t s n record_palette[OF p]])
  qed
next
  fix n assume "n\<in>nat"
  show "\<forall>p\<in>records(T,r,d,J). \<forall>q\<in>records(T,r,d,J). tall(r,p,n,d) \<and> p\<subseteq>q \<longrightarrow> tall(r,q,n,d)"
    by (intro ballI impI, erule conjE, rule height_open, assumption+)
qed

text \<open>All orders in this statement use reverse inclusion. The graph
  zero is the maximum. Even closure upwards can be omitted.\<close>

theorem dense_tree_obstruction:
  fixes P T r and d :: "i\<Rightarrow>i" and J :: "[i,i]\<Rightarrow>o"
  defines P_def: "P\<equiv>records(T,r,d,J)"
  assumes c: "indexed_choice(nat)" and t: "rooted(T,r,d,J)"
    and s: "fresh_pair(T,J)" and a: "tree_supports(T,r,J)"
  shows "0\<in>P \<and> P\<subseteq>palettes(T,r) \<and> (\<forall>u\<in>palettes(T,r). \<exists>p\<in>P. u\<subseteq>p) \<and>
    separates_colours(P) \<and> thinning(nat,P,\<lambda>p q. extends_both(P,p,q)) \<and>
    demands_work(P,r,d) \<and> \<not>(\<exists>F. directed_in(P,F) \<and> meets_heights(F,r,d))"
proof -
  have r: "0\<in>P" unfolding P_def by (rule root_record[OF t])
  have m: "P\<subseteq>palettes(T,r)" unfolding P_def records_def by blast
  have z: "\<And>u. u\<in>palettes(T,r) \<Longrightarrow> \<exists>p\<in>P. u\<subseteq>p" unfolding P_def by (rule dense_records[OF t s])
  have b: "separates_colours(P)" by (rule dense_separates[OF m z])
  have w: "thinning(nat,P,\<lambda>p q. extends_both(P,p,q))" unfolding P_def by (rule tree_thinning[OF c t s])
  have k: "demands_work(P,r,d)" unfolding P_def by (rule height_demands[OF t s])
  have n: "\<not>(\<exists>F. directed_in(P,F) \<and> meets_heights(F,r,d))"
    unfolding P_def using no_directed_solution[OF t a] by blast
  show ?thesis using r m b w k n z by blast
qed

end
