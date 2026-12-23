section \<open>Defeat a countable collection below any given clique\<close>
theory Missing_Offers imports More_Vertices
begin

lemma finite_is_countable: "F\<in>Fin(X) \<Longrightarrow> F \<lesssim> nat"
  by (induct rule: Fin_induct, rule empty_lepollI, erule countable_cons)

lemma union_of_demands:
  assumes d: "dependent_steps" and h: "I \<lesssim> nat" and s: "I\<subseteq>large_regions(X,R,n)"
  shows "(\<Union>B\<in>I. forced_set(X,B)) \<lesssim> nat"
  by (rule DC_countable_union[OF d h], rule finite_is_countable, rule forces_finite,
      rule large_positive, erule subsetD[OF s])

lemma blocking_condition:
  assumes u: "undirected(R)" and a: "flexible(X,R)" and p: "p\<in>cliques(X,R)"
    and b: "B\<in>positives(cliques(X,R),clique_order(X,R))"
    and i: "y\<in>forced_set(X,B)" and j: "x\<in>p" and ne: "x\<noteq>y" and h: "\<langle>x,y\<rangle>\<notin>R"
  defines "C \<equiv> positives(cliques(X,R),clique_order(X,R))"
  shows "\<not>together(C,incl_order(C),principal_part(cliques(X,R),clique_order(X,R),p),B)"
proof
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  assume t: "together(C,incl_order(C),principal_part(?P,?r,p),B)"
  obtain A where v: "A\<in>C" and w: "A\<subseteq>principal_part(?P,?r,p)" and e: "A\<subseteq>B"
    using t unfolding together_def by (simp only: below_part, blast)
  obtain q where q: "q\<in>A" by (rule not_emptyE[OF pos_live[OF v[unfolded C_def]]])
  have k: "q\<in>?P" by (rule subsetD[OF pos_sub[OF b] subsetD[OF e q]])
  have f: "\<langle>q,p\<rangle>\<in>?r" by (rule principal_reflects[OF clique_is_order clique_separative[OF a u] p subsetD[OF w q]])
  have l: "p\<subseteq>q" using f by (simp only: larger_iff)
  have z: "y\<in>q" using i subsetD[OF e q] unfolding forced_set_def by blast
  show False by (rule notE[OF h clique_edge[OF k subsetD[OF l j] z ne]])
qed

theorem miss_collection:
  assumes d: "dependent_steps" and u: "undirected(R)" and a: "flexible(X,R)" and p: "p\<in>cliques(X,R)"
    and k: "\<not> n \<lesssim> p" and h: "I \<lesssim> nat" and s: "I\<subseteq>large_regions(X,R,n)"
  defines "C \<equiv> positives(cliques(X,R),clique_order(X,R))"
  shows "\<exists>q\<in>cliques(X,R). p\<subseteq>q \<and> (\<forall>B\<in>I. \<not>together(C,incl_order(C),principal_part(cliques(X,R),clique_order(X,R),q),B))"
proof -
  let ?T = "(\<Union>B\<in>I. forced_set(X,B))"
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  have j: "?T\<subseteq>X" by (unfold forced_set_def, blast)
  obtain x where x: "x\<in>X-(?T\<union>p)" and z: "cons(x,p)\<in>?P" and r: "\<forall>y\<in>?T-p. \<langle>x,y\<rangle>\<notin>R"
    using avoid_vertices[OF a u j union_of_demands[OF d h s] p] by blast
  show ?thesis
  proof (rule bexI[OF _ z], rule conjI, blast, intro ballI)
    fix B assume b: "B\<in>I"
    have l: "B\<in>large_regions(X,R,n)" by (rule subsetD[OF s b])
    have i: "\<not>forced_set(X,B)\<subseteq>p" by (intro notI, rule notE[OF k], rule lepoll_trans[OF forces_many[OF u a l]], erule subset_imp_lepoll)
    obtain y where y: "y\<in>forced_set(X,B)" and v: "y\<notin>p" using i by blast
    have o: "y\<in>?T-p" using y v b by blast
    have ne: "x\<noteq>y" using x o by blast
    show "\<not>together(C,incl_order(C),principal_part(?P,?r,cons(x,p)),B)"
      by (unfold C_def, rule blocking_condition[OF u a z large_positive[OF l] y consI1 ne bspec[OF r o]])
  qed
qed

end
