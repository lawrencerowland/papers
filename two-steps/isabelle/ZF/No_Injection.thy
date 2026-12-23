section \<open>Infinitely many vertices with no possible injection from the naturals\<close>
theory No_Injection imports Finite_Images
begin

lemma restrict_countable:
  assumes u: "undirected(R)" and a: "flexible(X,R)" and p: "p\<in>cliques(X,R)"
    and y: "T\<subseteq>X" and t: "T \<lesssim> nat"
  shows "\<exists>v\<in>cliques(X,R). p\<subseteq>v \<and> (\<forall>q\<in>cliques(X,R). v\<subseteq>q \<longrightarrow> q\<inter>T\<subseteq>p)"
proof -
  obtain x where x: "x\<in>X-(T\<union>p)" and k: "cons(x,p)\<in>cliques(X,R)" and z: "\<forall>w\<in>T-p. \<langle>x,w\<rangle>\<notin>R"
    using avoid_vertices[OF a u y t p] by blast
  show ?thesis
  proof (rule bexI[OF _ k], rule conjI, blast, intro ballI impI subsetI)
    fix q w assume q: "q\<in>cliques(X,R)" and h: "cons(x,p)\<subseteq>q" and w: "w\<in>q\<inter>T"
    have j: "x\<in>q" and i: "x\<noteq>w" using h x w by blast+
    have e: "\<langle>x,w\<rangle>\<in>R" by (rule clique_edge[OF q j IntD1[OF w] i])
    show "w\<in>p" using e z w by blast
  qed
qed

theorem no_boolean_injection:
  assumes d: "dependent_steps" and g: "trace_graph(X,R)" and b: "b\<in>positives(cliques(X,R),clique_order(X,R))"
  shows "\<not>injects_into_clique(X,R,b,A)"
proof
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  let ?T = "all_outputs(X,A)"
  assume h: "injects_into_clique(X,R,b,A)"
  have u: "undirected(R)" and a: "flexible(X,R)" using g unfolding trace_graph_def by blast+
  obtain p where y: "p\<in>b" by (rule not_emptyE[OF pos_live[OF b]])
  have p: "p\<in>?P" by (rule subsetD[OF pos_sub[OF b] y])
  obtain n where n: "n\<in>nat" and z: "p \<approx> n" using Fin_into_Finite[OF clique_fin[OF p]] unfolding Finite_def by blast
  have e: "?T\<subseteq>X" unfolding all_outputs_def possible_def by blast
  obtain v where v: "v\<in>?P" and l: "p\<subseteq>v" and i: "\<forall>q\<in>?P. v\<subseteq>q \<longrightarrow> q\<inter>?T\<subseteq>p"
    using restrict_countable[OF u a p e countable_outputs[OF d g h]] by blast
  have j: "v\<in>b" by (rule region_down[OF clique_is_order pos_region[OF b] v _ y], simp add: larger_iff p v l)
  obtain q where q: "q\<in>b" and k: "v\<subseteq>q" and r: "succ(n) \<lesssim> named_so_far(X,A,succ(n),q)"
    using many_labels[OF h b j nat_succI[OF n]] by blast
  have t: "q\<inter>?T\<subseteq>p" by (rule mp[OF bspec[OF i subsetD[OF pos_sub[OF b] q]] k])
  have w: "succ(n) \<lesssim> p" by (rule lepoll_trans[OF r subset_imp_lepoll[OF subset_trans[OF named_in_both[OF u a h nat_succI[OF n]] t]]])
  show False by (rule succ_lepoll_natE[OF lepoll_eq_trans[OF w z] n])
qed

end
