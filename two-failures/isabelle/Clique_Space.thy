section \<open>Counting disjoint open sets and missing the dense sequence\<close>
theory Clique_Space imports Compact_Cliques No_Linked_Family
begin

definition cellular :: "[i,i,i]\<Rightarrow>o" where
  "cellular(X,P,A) \<equiv> (\<forall>U\<in>A. U\<noteq>0 \<and> window_open(X,P,U)) \<and>
     (\<forall>U\<in>A. \<forall>V\<in>A. U\<inter>V\<noteq>0 \<longrightarrow> U=V)"

definition cones_in :: "[i,i]\<Rightarrow>i" where
  "cones_in(P,A) \<equiv> {p\<in>P. \<exists>U\<in>A. inside_cone(P,p)\<subseteq>U}"

lemma same_open:
  assumes d: "cellular(X,cliques(X,R),A)" and u: "U\<in>A" "inside_cone(cliques(X,R),p)\<subseteq>U"
    and v: "V\<in>A" "inside_cone(cliques(X,R),q)\<subseteq>V"
    and t: "together(cliques(X,R),clique_order(X,R),p,q)"
  shows "U=V"
proof -
  obtain z where z: "z\<in>cliques(X,R)" "p\<subseteq>z" "q\<subseteq>z"
    using t unfolding together_def by (simp only: larger_iff, blast)
  have i: "z\<in>U" and j: "z\<in>V" using z u(2) v(2) unfolding inside_cone_def by blast+
  show ?thesis by (rule mp[OF bspec[OF bspec[OF conjunct2[OF d[unfolded cellular_def]] u(1)] v(1)]
     not_emptyI[OF IntI[OF i j]]])
qed

theorem cellular_countable:
  assumes g: "trace_graph(X,R)" and d: "cellular(X,cliques(X,R),A)"
  shows "A \<lesssim> nat"
proof -
  let ?P = "cliques(X,R)"
  let ?D = "cones_in(?P,A)"
  have e: "?D\<in>Pow(?P)" unfolding cones_in_def by blast
  have u: "undirected(R)" and a: "flexible(X,R)" using g unfolding trace_graph_def by blast+
  have l: "\<forall>D\<in>Pow(?P). \<exists>E\<in>Pow(X). E \<lesssim> nat \<and> bridges(?P,clique_order(X,R),D,E)"
    using g unfolding trace_graph_def by blast
  obtain E where i: "E \<lesssim> nat" and b: "bridges(?P,clique_order(X,R),?D,E)" using bspec[OF l e] by blast
  obtain k where k: "k\<in>inj(Fin(E),nat)" using finite_labels[OF i] unfolding lepoll_def by blast
  let ?Z = "\<lambda>U n. \<exists>p\<in>?P. inside_cone(?P,p)\<subseteq>U \<and> k`(p\<inter>E)=n"
  have f: "\<And>p. p\<in>?P \<Longrightarrow> p\<inter>E\<in>Fin(E)"
    by (rule Finite_Fin[OF subset_Finite[OF Int_lower1] Int_lower2], erule clique_fin[THEN Fin_into_Finite])
  show ?thesis
  proof (rule numbered_by[where C="?Z"])
    fix U assume h: "U\<in>A"
    have o: "U\<noteq>0 \<and> window_open(X,?P,U)" by (rule bspec[OF conjunct1[OF d[unfolded cellular_def]] h])
    obtain p where p: "p\<in>?P" "inside_cone(?P,p)\<subseteq>U"
      using initial_window[OF conjunct2[OF o] conjunct1[OF o] a u] by blast
    show "\<exists>n\<in>nat. ?Z(U,n)"
      by (rule bexI[OF _ apply_type[OF inj_is_fun[OF k] f[OF p(1)]]], rule bexI[OF _ p(1)], simp add: p)
  next
    fix U V n assume j: "U\<in>A" and h: "V\<in>A" and "n\<in>nat" and r: "?Z(U,n)" and s: "?Z(V,n)"
    obtain p where p: "p\<in>?P" "inside_cone(?P,p)\<subseteq>U" "k`(p\<inter>E)=n" using r by blast
    obtain q where q: "q\<in>?P" "inside_cone(?P,q)\<subseteq>V" "k`(q\<inter>E)=n" using s by blast
    have pD: "p\<in>?D" using p(1,2) j unfolding cones_in_def by blast
    have qD: "q\<in>?D" using q(1,2) h unfolding cones_in_def by blast
    have eq: "p\<inter>E=q\<inter>E" by (rule inj_apply_equality[OF k trans[OF p(3) sym[OF q(3)]] f[OF p(1)] f[OF q(1)]])
    obtain t where z: "t\<in>?D" "together(?P,clique_order(X,R),t,p)" "together(?P,clique_order(X,R),t,q)"
      using bridge[OF b pD qD eq] by blast
    obtain W where w: "W\<in>A" "inside_cone(?P,t)\<subseteq>W" using z(1) unfolding cones_in_def by blast
    show "U=V" by (rule trans[OF sym[OF same_open[OF d w j p(2) z(2)]] same_open[OF d w h q(2) z(3)]])
  qed
qed

theorem size_dense_open:
  assumes a: "flexible(X,R)" and u: "undirected(R)" and n: "n\<in>nat"
  shows "window_open(X,cliques(X,R),many_vertices(X,R,n)) \<and>
     (\<forall>U. window_open(X,cliques(X,R),U) \<longrightarrow> U\<noteq>0 \<longrightarrow> U\<inter>many_vertices(X,R,n)\<noteq>0)"
proof (intro conjI)
  let ?P = "cliques(X,R)"
  show "window_open(X,?P,many_vertices(X,R,n))"
  proof (unfold window_open_def many_vertices_def, rule conjI[OF Collect_subset], rule ballI)
    fix p assume p: "p\<in>{t\<in>?P. n \<lesssim> t}"
    have i: "n \<lesssim> p" using p by blast
    show "\<exists>H\<in>Fin(X-p). window(?P,p,H)\<subseteq>{t\<in>?P. n \<lesssim> t}"
      proof (rule bexI[where x=0], unfold window_def, rule subsetI)
      fix t assume t: "t\<in>{q\<in>?P. p\<subseteq>q \<and> q\<inter>0=0}"
      have l: "p\<subseteq>t" using t by blast
      show "t\<in>{t\<in>?P. n \<lesssim> t}" using t lepoll_trans[OF i subset_imp_lepoll[OF l]] by blast
    next
      show "0\<in>Fin(X-p)" by simp
    qed
  qed
  show "\<forall>U. window_open(X,?P,U) \<longrightarrow> U\<noteq>0 \<longrightarrow> U\<inter>many_vertices(X,R,n)\<noteq>0"
  proof (intro allI impI)
    fix U assume o: "window_open(X,?P,U)" and v: "U\<noteq>0"
    obtain p where p: "p\<in>?P" "inside_cone(?P,p)\<subseteq>U" using initial_window[OF o v a u] by blast
    obtain q where q: "q\<in>many_vertices(X,R,n)" "\<langle>q,p\<rangle>\<in>clique_order(X,R)"
      using bspec[OF conjunct2[OF many_dense[OF u a n, unfolded req_dense_def]] p(1)] by blast
    have qu: "q\<in>U" using p(2) q(2) unfolding inside_cone_def by (simp only: larger_iff, blast)
    show "U\<inter>many_vertices(X,R,n)\<noteq>0" by (rule not_emptyI[OF IntI[OF qu q(1)]])
  qed
qed

lemma nowhere_all_sizes:
  "\<not>(\<forall>n\<in>nat. p\<in>many_vertices(X,R,n))"
proof
  assume h: "\<forall>n\<in>nat. p\<in>many_vertices(X,R,n)"
  have p: "p\<in>cliques(X,R)" using bspec[OF h nat_0I] unfolding many_vertices_def by blast
  obtain n where n: "n\<in>nat" "p \<approx> n" using Fin_into_Finite[OF clique_fin[OF p]] unfolding Finite_def by blast
  have w: "succ(n) \<lesssim> p" using bspec[OF h nat_succI[OF n(1)]] unfolding many_vertices_def by blast
  show False by (rule succ_lepoll_natE[OF lepoll_eq_trans[OF w n(2)] n(1)])
qed

end
