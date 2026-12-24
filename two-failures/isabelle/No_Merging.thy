section \<open>No single rule can complete all compatible pairs\<close>
theory No_Merging imports Joining_Records
begin

lemma list_requests:
  assumes c: "indexed_choice(nat)" and h: "thinning(nat,P,\<lambda>p q. extends_both(P,p,q))"
    and d: "\<And>n p. \<lbrakk>n\<in>nat; p\<in>P\<rbrakk> \<Longrightarrow> \<exists>q\<in>P. p\<subseteq>q \<and> H(n,q)"
  shows "\<exists>L\<in>nat->(nat->P). \<forall>n\<in>nat. (\<forall>i\<in>nat. H(n,L`n`i)) \<and>
    (\<forall>p\<in>P. \<exists>i\<in>nat. extends_both(P,p,L`n`i))"
proof (rule choose_indexed[OF c])
  fix n assume n: "n\<in>nat"
  let ?D = "{q\<in>P. H(n,q)}"
  have u: "\<forall>p\<in>P. \<exists>q\<in>P. p\<subseteq>q \<and> H(n,q)"
    by (rule ballI, rule d[OF n], assumption)
  have b: "hits_all(P,?D,\<lambda>p q. extends_both(P,p,q))"
  proof (unfold hits_all_def, rule ballI)
    fix p assume p: "p\<in>P"
    obtain q where q: "q\<in>P" "p\<subseteq>q" "H(n,q)" using bspec[OF u p] by blast
    have a: "q\<in>?D" using q(1,3) by auto
    show "\<exists>q\<in>?D. extends_both(P,p,q)"
      by (rule bexI[OF _ a], unfold extends_both_def, rule bexI[OF _ q(1)], use q(2) in auto)
  qed
  have x: "?D\<in>Pow(P)" by blast
  obtain g where g: "g\<in>nat->?D" "\<forall>p\<in>P. \<exists>i\<in>nat. extends_both(P,p,g`i)"
    using mp[OF bspec[OF h[unfolded thinning_def] x] b] unfolding short_list_def by blast
  have t: "g\<in>nat->P" by (rule fun_weaken_type[OF g(1) Collect_subset])
  have k: "\<forall>i\<in>nat. H(n,g`i)"
  proof (rule ballI)
    fix i assume i: "i\<in>nat" show "H(n,g`i)" using apply_type[OF g(1) i] by simp
  qed
  show "\<exists>g\<in>nat->P. (\<forall>i\<in>nat. H(n,g`i)) \<and> (\<forall>p\<in>P. \<exists>i\<in>nat. extends_both(P,p,g`i))"
    by (rule bexI[OF _ t], rule conjI[OF k g(2)])
qed


lemma using_merger:
  assumes c: "indexed_choice(nat)" and h: "thinning(nat,P,\<lambda>p q. extends_both(P,p,q))"
    and d: "\<And>n p. \<lbrakk>n\<in>nat; p\<in>P\<rbrakk> \<Longrightarrow> \<exists>q\<in>P. p\<subseteq>q \<and> H(n,q)" and a: "a\<in>P" and m: "merger(P,B)"
  shows "\<exists>F. directed_in(P,F) \<and> (\<forall>n\<in>nat. \<exists>p\<in>F. \<exists>q\<in>P. q\<subseteq>p \<and> H(n,q))"
proof -
  obtain L where y: "L\<in>nat->(nat->P)" and g: "\<forall>n\<in>nat. (\<forall>i\<in>nat. H(n,L`n`i)) \<and>
    (\<forall>p\<in>P. \<exists>i\<in>nat. extends_both(P,p,L`n`i))" using list_requests[where H=H, OF c h d] by blast
  let ?i = "\<lambda>n p. \<mu> i. i\<in>nat \<and> extends_both(P,p,L`n`i)"
  let ?q = "\<lambda>n p. L`n`?i(n,p)"
  show ?thesis
  proof (rule unbounded_range[where R="\<lambda>i p. \<exists>q\<in>P. q\<subseteq>p \<and> H(i,q)" and K="\<lambda>n p. B(p,?q(n,p))", OF a])
    fix n p assume n: "n\<in>nat" and p: "p\<in>P"
    note z = bspec[OF g n]
    have i: "?i(n,p)\<in>nat \<and> extends_both(P,p,?q(n,p))"
      by (rule first_on_list[where R="\<lambda>i. extends_both(P,p,L`n`i)", OF Ord_nat bspec[OF conjunct2[OF z] p]])
    have q: "?q(n,p)\<in>P" by (rule apply_type[OF apply_type[OF y n] conjunct1[OF i]])
    note u = mp[OF bspec[OF bspec[OF m[unfolded merger_def] p] q] conjunct2[OF i]]
    have k: "\<exists>q\<in>P. q\<subseteq>B(p,?q(n,p)) \<and> H(n,q)"
      by (rule bexI[OF _ q], rule conjI[OF conjunct2[OF conjunct2[OF u]] bspec[OF conjunct1[OF z] conjunct1[OF i]]])
    show "B(p,?q(n,p))\<in>P \<and> p\<subseteq>B(p,?q(n,p)) \<and> (\<exists>q\<in>P. q\<subseteq>B(p,?q(n,p)) \<and> H(n,q))" using k u by simp
  qed
qed

theorem filter_with_merger:
  assumes c: "indexed_choice(nat)" and h: "thinning(nat,P,\<lambda>p q. extends_both(P,p,q))"
    and d: "\<And>n p. \<lbrakk>n\<in>nat; p\<in>P\<rbrakk> \<Longrightarrow> \<exists>q\<in>P. p\<subseteq>q \<and> H(n,q)" and a: "a\<in>P" and m: "merger(P,B)"
  shows "\<exists>F. directed_in(P,F) \<and> up_closed(P,F) \<and> (\<forall>n\<in>nat. \<exists>p\<in>F. H(n,p))"
proof -
  obtain G where g: "directed_in(P,G)" "\<forall>n\<in>nat. \<exists>p\<in>G. \<exists>q\<in>P. q\<subseteq>p \<and> H(n,q)"
    using using_merger[where H=H, OF c h d a m] by blast
  let ?F = "{q\<in>P. \<exists>p\<in>G. q\<subseteq>p}"
  have u: "G\<subseteq>?F" using g(1) unfolding directed_in_def by blast
  have v: "up_closed(P,?F)" unfolding up_closed_def by blast
  have w: "\<forall>q\<in>?F. \<forall>z\<in>?F. \<exists>r\<in>?F. q\<subseteq>r \<and> z\<subseteq>r"
  proof (intro ballI)
    fix q z assume q: "q\<in>?F" and z: "z\<in>?F"
    obtain p where p: "p\<in>G" "q\<subseteq>p" using q by blast
    obtain k where k: "k\<in>G" "z\<subseteq>k" using z by blast
    obtain r where r: "r\<in>G" "p\<subseteq>r" "k\<subseteq>r" using
      bspec[OF bspec[OF conjunct2[OF conjunct2[OF g(1)[unfolded directed_in_def]]] p(1)] k(1)] by blast
    show "\<exists>r\<in>?F. q\<subseteq>r \<and> z\<subseteq>r" by (rule bexI[OF _ subsetD[OF u r(1)]], rule conjI[OF subset_trans[OF p(2) r(2)] subset_trans[OF k(2) r(3)]])
  qed
  have ne: "G\<noteq>0" by (rule conjunct1[OF conjunct2[OF g(1)[unfolded directed_in_def]]])
  have nz: "?F\<noteq>0" using u ne by blast
  have t: "directed_in(P,?F)" unfolding directed_in_def
    by (rule conjI, rule Collect_subset, rule conjI[OF nz w])
  have j: "\<forall>n\<in>nat. \<exists>q\<in>?F. H(n,q)"
  proof (rule ballI)
    fix n assume n: "n\<in>nat"
    obtain p where p: "p\<in>G" "\<exists>q\<in>P. q\<subseteq>p \<and> H(n,q)" using bspec[OF g(2) n] by blast
    obtain q where q: "q\<in>P" "q\<subseteq>p" "H(n,q)" using p(2) by blast
    have b: "q\<in>?F" by (rule CollectI[OF q(1)], rule bexI[OF _ p(1)], rule q(2))
    show "\<exists>q\<in>?F. H(n,q)" by (rule bexI[OF _ b], rule q(3))
  qed
  show ?thesis by (rule exI[where x="?F"], rule conjI[OF t conjI[OF v j]])
qed

theorem no_merger:
  assumes c: "indexed_choice(nat)" and t: "rooted(T,r,d,J)" and s: "fresh_pair(T,J)"
    and a: "tree_supports(T,r,J)"
  shows "\<not>merger(records(T,r,d,J),B)"
proof
  let ?P = "records(T,r,d,J)"
  assume m: "merger(?P,B)"
  have e: "\<And>n p. \<lbrakk>n\<in>nat; p\<in>?P\<rbrakk> \<Longrightarrow> \<exists>q\<in>?P. p\<subseteq>q \<and> tall(r,q,n,d)"
    by (rule demand_from_palette[OF t s _ record_palette], assumption+)
  obtain F where f: "directed_in(?P,F)" "meets_heights(F,r,d)"
    using filter_with_merger[where H="\<lambda>n p. tall(r,p,n,d)", OF c tree_thinning[OF c t s] e root_record[OF t] m]
    unfolding meets_heights_def by blast
  show False by (rule notE[OF no_directed_solution[OF t a f(1)] f(2)])
qed

end
