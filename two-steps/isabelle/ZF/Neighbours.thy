section \<open>Prescribe the neighbours on a countable set\<close>
theory Neighbours imports Clique_Order
begin

definition flexible :: "[i,i]\<Rightarrow>o" where
  "flexible(X,R) \<equiv> \<forall>E\<in>Pow(X). E \<lesssim> nat \<longrightarrow> (\<forall>A\<in>Pow(E). \<exists>x\<in>X-E. \<forall>v\<in>E. (\<langle>x,v\<rangle>\<in>R \<longleftrightarrow> v\<in>A))"

lemma prescribed:
  assumes a: "flexible(X,R)" and s: "E\<subseteq>X" and k: "E \<lesssim> nat" and i: "A\<subseteq>E"
  shows "\<exists>x\<in>X-E. \<forall>v\<in>E. (\<langle>x,v\<rangle>\<in>R \<longleftrightarrow> v\<in>A)"
  by (rule bspec[OF mp[OF bspec[OF a[unfolded flexible_def] PowI[OF s]] k] PowI[OF i]])

lemma countable_cons:
  assumes h: "E \<lesssim> nat"
  shows "cons(x,E) \<lesssim> nat"
  by (rule lepoll_trans[OF cons_lepoll_cong[OF h mem_not_refl] nat_cons_lepoll[OF lepoll_refl]])

lemma countable_plus_finite:
  assumes h: "E \<lesssim> nat" and t: "F\<in>Fin(X)"
  shows "E\<union>F \<lesssim> nat"
using t proof (induct rule: Fin_induct)
  case 0
  show ?case by (simp add: h)
next
  case (cons x F)
  have e: "E\<union>cons(x,F)=cons(x,E\<union>F)" by blast
  show ?case by (subst e, rule countable_cons[OF cons.hyps(4)])
qed

lemma avoid_vertices:
  assumes a: "flexible(X,R)" and u: "undirected(R)" and t: "T\<subseteq>X" and h: "T \<lesssim> nat" and p: "p\<in>cliques(X,R)"
  shows "\<exists>x\<in>X-(T\<union>p). cons(x,p)\<in>cliques(X,R) \<and> (\<forall>y\<in>T-p. \<langle>x,y\<rangle>\<notin>R)"
proof -
  have s: "T\<union>p\<subseteq>X" using t clique_sub[OF p] by blast
  have k: "T\<union>p \<lesssim> nat" by (rule countable_plus_finite[OF h clique_fin[OF p]])
  obtain x where x: "x\<in>X-(T\<union>p)" and r: "\<forall>v\<in>T\<union>p. (\<langle>x,v\<rangle>\<in>R \<longleftrightarrow> v\<in>p)" using prescribed[OF a s k Un_upper2] by blast
  have d: "\<forall>v\<in>p. \<langle>x,v\<rangle>\<in>R" using r by blast
  show ?thesis by (rule bexI[OF _ x], rule conjI[OF add_one_vertex[OF u p DiffD1[OF x] d]], use r in blast)
qed

theorem clique_separative:
  assumes a: "flexible(X,R)" and u: "undirected(R)"
  shows "separative_order(cliques(X,R),clique_order(X,R))"
proof (unfold separative_order_def, intro ballI impI)
  fix p q assume p: "p\<in>cliques(X,R)" and q: "q\<in>cliques(X,R)" and k: "\<langle>p,q\<rangle>\<notin>clique_order(X,R)"
  obtain y where y: "y\<in>q" and z: "y\<notin>p" using k p q by (simp only: larger_iff, blast)
  have t: "{y}\<subseteq>X" using y clique_sub[OF q] by blast
  have h: "{y} \<lesssim> nat" by (rule countable_cons[OF empty_lepollI])
  obtain x where x: "x\<in>X-({y}\<union>p)" and f: "cons(x,p)\<in>cliques(X,R)" and d: "\<forall>v\<in>{y}-p. \<langle>x,v\<rangle>\<notin>R"
    using avoid_vertices[OF a u t h p] by blast
  have m: "\<langle>cons(x,p),p\<rangle>\<in>clique_order(X,R)" by (simp add: larger_iff f p, blast)
  have i: "\<not>together(cliques(X,R),clique_order(X,R),cons(x,p),q)"
  proof
    assume v: "together(cliques(X,R),clique_order(X,R),cons(x,p),q)"
    show False using together_span[OF v] d y x z unfolding spans_def by blast
  qed
  show "\<exists>v\<in>cliques(X,R). \<langle>v,p\<rangle>\<in>clique_order(X,R) \<and> \<not>together(cliques(X,R),clique_order(X,R),v,q)"
    by (rule bexI[OF _ f], rule conjI[OF m i])
qed

end
