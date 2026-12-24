section \<open>A family supplies a common neighbour\<close>
theory Trace_Bridge imports Neighbours
begin

text \<open>In the application the family D will be the union of the regions
  offered to us. No assertion about an arbitrary lookalike is needed.
  The two together clauses can have different lower bounds.\<close>

definition bridges :: "[i,i,i,i]\<Rightarrow>o" where
  "bridges(P,r,D,E) \<equiv> \<forall>p\<in>D. \<forall>q\<in>D. p\<inter>E=q\<inter>E \<longrightarrow>
     (\<exists>v\<in>D. together(P,r,v,p) \<and> together(P,r,v,q))"

definition trace_graph :: "[i,i]\<Rightarrow>o" where
  "trace_graph(X,R) \<equiv> undirected(R) \<and> flexible(X,R) \<and>
    (\<forall>D\<in>Pow(cliques(X,R)). \<exists>E\<in>Pow(X). E \<lesssim> nat \<and>
      bridges(cliques(X,R),clique_order(X,R),D,E))"

lemma support_for:
  assumes h: "trace_graph(X,R)" and f: "F\<subseteq>positives(cliques(X,R),clique_order(X,R))"
  obtains E where "E \<lesssim> nat" "bridges(cliques(X,R),clique_order(X,R),\<Union>F,E)"
    "\<And>p. p\<in>\<Union>F \<Longrightarrow> p\<inter>E\<in>Fin(E)"
proof -
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  have z: "\<Union>F\<subseteq>?P" using f by (blast dest: pos_sub)
  have k: "\<forall>D\<in>Pow(?P). \<exists>E\<in>Pow(X). E \<lesssim> nat \<and> bridges(?P,?r,D,E)"
    using h unfolding trace_graph_def by blast
  obtain E where i: "E \<lesssim> nat" and b: "bridges(?P,?r,\<Union>F,E)"
    using bspec[OF k PowI[OF z]] by blast
  have g: "\<And>p. p\<in>\<Union>F \<Longrightarrow> p\<inter>E\<in>Fin(E)"
  proof -
    fix p assume p: "p\<in>\<Union>F"
    have q: "Finite(p)" by (rule Fin_into_Finite[OF clique_fin[OF subsetD[OF z p]]])
    show "p\<inter>E\<in>Fin(E)" by (rule Finite_Fin[OF subset_Finite[OF Int_lower1 q] Int_lower2])
  qed
  show thesis by (rule that[OF i b g])
qed

lemma bridge:
  assumes h: "bridges(P,r,D,E)" and a: "p\<in>D" and b: "q\<in>D" and e: "p\<inter>E=q\<inter>E"
  shows "\<exists>v\<in>D. together(P,r,v,p) \<and> together(P,r,v,q)"
  by (rule mp[OF bspec[OF bspec[OF h[unfolded bridges_def] a] b] e])

end
