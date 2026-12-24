section \<open>The identical sets of conditions in both orders\<close>
theory Same_Requests imports No_Merging
begin

lemma ordinary_union:
  "merger(palettes(T,r),\<lambda>p q. p\<union>q)"
proof (unfold merger_def, intro ballI impI)
  fix p q assume "extends_both(palettes(T,r),p,q)"
  then obtain v where v: "v\<in>palettes(T,r)" "p\<subseteq>v" "q\<subseteq>v" unfolding extends_both_def by blast
  have u: "p\<union>q\<subseteq>v" using v by blast
  show "p\<union>q\<in>palettes(T,r) \<and> p\<subseteq>p\<union>q \<and> q\<subseteq>p\<union>q" using palette_part[OF v(1) u] by blast
qed

lemma ordinary_thins:
  assumes c: "indexed_choice(nat)"
  shows "thinning(nat,palettes(T,r),\<lambda>p q. extends_both(palettes(T,r),p,q))"
proof -
  have d: "\<And>u. u\<in>palettes(T,r) \<Longrightarrow> \<exists>v\<in>palettes(T,r). u\<subseteq>v" by blast
  show ?thesis by (rule dense_thinning[OF c subset_refl d])
qed

definition same_demands :: "[i,i,i,i\<Rightarrow>i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "same_demands(F,T,r,d,J) \<equiv> \<forall>n\<in>nat. \<exists>p\<in>F. p\<in>records(T,r,d,J) \<and> tall(r,p,n,d)"

theorem ordinary_solution:
  assumes c: "indexed_choice(nat)" and t: "rooted(T,r,d,J)" and s: "fresh_pair(T,J)"
  shows "\<exists>F. directed_in(palettes(T,r),F) \<and> up_closed(palettes(T,r),F) \<and> same_demands(F,T,r,d,J)"
proof -
  let ?H = "\<lambda>n p. p\<in>records(T,r,d,J) \<and> tall(r,p,n,d)"
  have e: "\<And>n p. \<lbrakk>n\<in>nat; p\<in>palettes(T,r)\<rbrakk> \<Longrightarrow> \<exists>q\<in>palettes(T,r). p\<subseteq>q \<and> ?H(n,q)"
  proof -
    fix n p assume n: "n\<in>nat" and p: "p\<in>palettes(T,r)"
    obtain q where q: "q\<in>records(T,r,d,J)" "p\<subseteq>q" "tall(r,q,n,d)" using demand_from_palette[OF t s n p] by blast
    show "\<exists>q\<in>palettes(T,r). p\<subseteq>q \<and> ?H(n,q)" by (rule bexI[OF _ record_palette[OF q(1)]], use q in simp)
  qed
  show ?thesis unfolding same_demands_def
    by (rule filter_with_merger[where H="?H", OF c ordinary_thins[OF c] e empty_palette ordinary_union])
qed

theorem same_requests_separate:
  assumes c: "indexed_choice(nat)" and t: "rooted(T,r,d,J)" and s: "fresh_pair(T,J)"
    and a: "tree_supports(T,r,J)"
  shows "(\<exists>F. directed_in(palettes(T,r),F) \<and> up_closed(palettes(T,r),F) \<and> same_demands(F,T,r,d,J))
      \<and> \<not>(\<exists>G. directed_in(records(T,r,d,J),G) \<and> same_demands(G,T,r,d,J))"
proof (rule conjI[OF ordinary_solution[OF c t s]])
  show "\<not>(\<exists>G. directed_in(records(T,r,d,J),G) \<and> same_demands(G,T,r,d,J))"
  proof
    assume "\<exists>G. directed_in(records(T,r,d,J),G) \<and> same_demands(G,T,r,d,J)"
    then obtain G where g: "directed_in(records(T,r,d,J),G)" "same_demands(G,T,r,d,J)" by blast
    have "meets_heights(G,r,d)" using g(2) unfolding same_demands_def meets_heights_def by blast
    then show False by (rule notE[OF no_directed_solution[OF t a g(1)]])
  qed
qed

end
