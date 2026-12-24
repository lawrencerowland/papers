section \<open>Pairwise compatibility already fails for the size requests\<close>
theory No_Linked_Family imports Clique_Supports
begin

definition linked_in :: "[i,i,i]\<Rightarrow>o" where
  "linked_in(C,r,F) \<equiv> F\<subseteq>C \<and> (\<forall>a\<in>F. \<forall>b\<in>F. together(C,r,a,b))"

definition required_vertices :: "[i,i]\<Rightarrow>i" where
  "required_vertices(X,F) \<equiv> \<Union>B\<in>F. forced_set(X,B)"

lemma shared_point:
  assumes h: "together(positives(P,r),incl_order(positives(P,r)),A,B)"
  shows "\<exists>p\<in>P. p\<in>A \<and> p\<in>B"
proof -
  obtain C where c: "C\<in>positives(P,r)" "C\<subseteq>A" "C\<subseteq>B"
    using h unfolding together_def below_part by blast
  obtain p where p: "p\<in>C" by (rule not_emptyE[OF pos_live[OF c(1)]])
  show ?thesis by (rule bexI[OF _ subsetD[OF pos_sub[OF c(1)] p]], use c p in blast)
qed

lemma linked_edges:
  assumes k: "linked_in(positives(cliques(X,R),clique_order(X,R)),
                   incl_order(positives(cliques(X,R),clique_order(X,R))),F)"
  shows "all_edges(R,required_vertices(X,F))"
proof (unfold all_edges_def, intro ballI impI)
  fix x y assume x: "x\<in>required_vertices(X,F)" and y: "y\<in>required_vertices(X,F)" and n: "x\<noteq>y"
  obtain A B where a: "A\<in>F" "\<forall>p\<in>A. x\<in>p" and b: "B\<in>F" "\<forall>p\<in>B. y\<in>p"
    using x y unfolding required_vertices_def forced_set_def by blast
  obtain p where p: "p\<in>cliques(X,R)" "p\<in>A" "p\<in>B"
    using shared_point[OF bspec[OF bspec[OF conjunct2[OF k[unfolded linked_in_def]] a(1)] b(1)]] by blast
  show "\<langle>x,y\<rangle>\<in>R" by (rule clique_edge[OF p(1) bspec[OF a(2) p(2)] bspec[OF b(2) p(3)] n])
qed

theorem linked_misses:
  assumes h: "exterior_twins(X,R)" and a: "flexible(X,R)" and u: "undirected(R)"
    and k: "linked_in(positives(cliques(X,R),clique_order(X,R)),
                   incl_order(positives(cliques(X,R),clique_order(X,R))),F)"
  shows "\<exists>n\<in>nat. F\<inter>large_regions(X,R,n)=0"
proof -
  let ?A = "required_vertices(X,F)"
  have s: "?A\<subseteq>X" unfolding required_vertices_def forced_set_def by blast
  have v: "Finite(?A)" by (rule mp[OF bspec[OF no_infinite_clique[OF h, unfolded ends_locally_def] PowI[OF s]] linked_edges[OF k]])
  obtain m where m: "m\<in>nat" "?A \<approx> m" using v unfolding Finite_def by blast
  show ?thesis
  proof (rule bexI[OF _ nat_succI[OF m(1)]], rule ccontr)
    assume h: "F\<inter>large_regions(X,R,succ(m))\<noteq>0"
    obtain B where b: "B\<in>F" "B\<in>large_regions(X,R,succ(m))" using h by blast
    have i: "forced_set(X,B)\<subseteq>?A" using b(1) unfolding required_vertices_def by blast
    have y: "succ(m) \<lesssim> ?A" by (rule lepoll_trans[OF forces_many[OF u a b(2)] subset_imp_lepoll[OF i]])
    show False by (rule succ_lepoll_natE[OF lepoll_eq_trans[OF y m(2)] m(1)])
  qed
qed

definition size_tests :: "[i,i]\<Rightarrow>i" where
  "size_tests(X,R) \<equiv> \<lambda>n\<in>nat. large_regions(X,R,n)"

lemma sizes_decrease:
  "many_vertices(X,R,succ(n))\<subseteq>many_vertices(X,R,n)"
proof (unfold many_vertices_def, rule subsetI)
  fix p assume h: "p\<in>{p\<in>cliques(X,R). succ(n) \<lesssim> p}"
  have k: "succ(n) \<lesssim> p" using h by blast
  have b: "n\<subseteq>succ(n)" unfolding succ_def by blast
  have "n \<lesssim> p" by (rule lepoll_trans[OF subset_imp_lepoll[OF b] k])
  then show "p\<in>{p\<in>cliques(X,R). n \<lesssim> p}" using h by blast
qed

lemma regions_decrease:
  "large_regions(X,R,succ(n))\<subseteq>large_regions(X,R,n)"
  using sizes_decrease[of X R n] unfolding large_regions_def part_request_def by blast

theorem boolean_obstruction:
  assumes g: "trace_graph(X,R)" and d: "exterior_twins(X,R)"
  shows "\<exists>B C D. B=regions(cliques(X,R),clique_order(X,R)) \<and> D=size_tests(X,R) \<and>
    region_algebra(cliques(X,R),B) \<and> C=B-{0} \<and> request_order(C,incl_order(C)) \<and>
    req_ccc(C,incl_order(C)) \<and> number_dense(C,incl_order(C),D) \<and>
    (\<forall>n\<in>nat. req_open(C,incl_order(C),D`n)) \<and>
    (\<forall>n\<in>nat. D`succ(n)\<subseteq>D`n) \<and> (\<forall>F. linked_in(C,incl_order(C),F) \<longrightarrow> (\<exists>n\<in>nat. F\<inter>(D`n)=0))"
proof -
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  let ?C = "positives(?P,?r)"
  let ?D = "size_tests(X,R)"
  have u: "undirected(R)" and a: "flexible(X,R)" using g unfolding trace_graph_def by blast+
  have i: "?C=regions(?P,?r)-{0}" by (simp add: positives_def)
  have k: "?D\<in>nat->Pow(?C)" by (unfold size_tests_def, rule lam_type, rule PowI, rule subsetI, erule large_positive)
  have q: "number_dense(?C,incl_order(?C),?D)"
    by (unfold number_dense_def, rule conjI[OF k], intro ballI, unfold size_tests_def, subst beta, assumption,
      erule large_dense[OF u a, THEN conjunct1])
  have s: "\<forall>n\<in>nat. req_open(?C,incl_order(?C),?D`n)"
    by (intro ballI, unfold size_tests_def, subst beta, assumption, erule large_dense[OF u a, THEN conjunct2])
  have m: "\<forall>n\<in>nat. ?D`succ(n)\<subseteq>?D`n"
    by (intro ballI, simp only: size_tests_def beta nat_succI, rule regions_decrease)
  have l: "\<forall>F. linked_in(?C,incl_order(?C),F) \<longrightarrow> (\<exists>n\<in>nat. F\<inter>(?D`n)=0)"
  proof (intro allI impI)
    fix F assume f: "linked_in(?C,incl_order(?C),F)"
    obtain n where n: "n\<in>nat" "F\<inter>large_regions(X,R,n)=0" using linked_misses[OF d a u f] by (blast 5)
    show "\<exists>n\<in>nat. F\<inter>(?D`n)=0" by (rule bexI[OF _ n(1)], simp only: size_tests_def beta[OF n(1)] n(2))
  qed
  show ?thesis by (rule exI[where x="regions(?P,?r)"], rule exI[where x="?C"], rule exI[where x="?D"],
    rule conjI[OF refl conjI[OF refl]], rule conjI[OF complete_algebra[OF clique_is_order]], rule conjI[OF i],
    rule conjI[OF pos_order[OF clique_is_order]], rule conjI[OF completed_ccc[OF g]], rule conjI[OF q conjI[OF s conjI[OF m l]]])
qed

end
