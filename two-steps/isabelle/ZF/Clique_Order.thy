section \<open>The order of finite cliques\<close>
theory Clique_Order imports Finite_Labels
begin

definition undirected :: "i\<Rightarrow>o" where
  "undirected(R) \<equiv> \<forall>x y. \<langle>x,y\<rangle>\<in>R \<longrightarrow> \<langle>y,x\<rangle>\<in>R"

definition cliques :: "[i,i]\<Rightarrow>i" where
  "cliques(X,R) \<equiv> {p\<in>Fin(X). \<forall>x\<in>p. \<forall>y\<in>p. x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R}"

definition enlarges :: "i\<Rightarrow>i" where
  "enlarges(P) \<equiv> {z\<in>P\<times>P. snd(z)\<subseteq>fst(z)}"

definition clique_order :: "[i,i]\<Rightarrow>i" where
  "clique_order(X,R) \<equiv> enlarges(cliques(X,R))"

definition spans :: "[i,i,i]\<Rightarrow>o" where
  "spans(R,p,q) \<equiv> \<forall>x\<in>p. \<forall>y\<in>q. x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R"

lemma undirectedD: "\<lbrakk>undirected(R); \<langle>x,y\<rangle>\<in>R\<rbrakk> \<Longrightarrow> \<langle>y,x\<rangle>\<in>R" unfolding undirected_def by blast
lemma clique_fin: "p\<in>cliques(X,R) \<Longrightarrow> p\<in>Fin(X)" unfolding cliques_def by blast
lemma clique_sub: "p\<in>cliques(X,R) \<Longrightarrow> p\<subseteq>X" by (drule clique_fin, erule FinD)
lemma clique_edge: "\<lbrakk>p\<in>cliques(X,R); x\<in>p; y\<in>p; x\<noteq>y\<rbrakk> \<Longrightarrow> \<langle>x,y\<rangle>\<in>R" unfolding cliques_def by blast
lemma clique_one: "x\<in>X \<Longrightarrow> {x}\<in>cliques(X,R)" by (unfold cliques_def, auto)
lemma clique_empty: "0\<in>cliques(X,R)" by (unfold cliques_def, auto)
lemma larger_iff: "\<langle>p,q\<rangle>\<in>clique_order(X,R) \<longleftrightarrow> p\<in>cliques(X,R) \<and> q\<in>cliques(X,R) \<and> q\<subseteq>p"
  by (simp add: clique_order_def enlarges_def)
lemma clique_is_order: "request_order(cliques(X,R),clique_order(X,R))"
proof -
  have a: "cliques(X,R)\<noteq>0" using clique_empty[of X R] by blast
  have b: "clique_order(X,R)\<subseteq>cliques(X,R)\<times>cliques(X,R)" unfolding clique_order_def enlarges_def by blast
  show ?thesis by (unfold request_order_def, rule conjI[OF a conjI[OF b]], simp only: larger_iff, blast)
qed

lemma add_one_vertex:
  assumes u: "undirected(R)" and p: "p\<in>cliques(X,R)" and x: "x\<in>X" and e: "\<forall>v\<in>p. \<langle>x,v\<rangle>\<in>R"
  shows "cons(x,p)\<in>cliques(X,R)"
proof -
  have t: "\<forall>v\<in>p. \<langle>v,x\<rangle>\<in>R" by (intro ballI, rule undirectedD[OF u], erule bspec[OF e])
  show ?thesis by (unfold cliques_def, rule CollectI[OF Fin.consI[OF x clique_fin[OF p]]],
    use e t p in \<open>unfold cliques_def, blast\<close>)
qed

lemma together_span:
  assumes a: "together(cliques(X,R),clique_order(X,R),p,q)"
  shows "spans(R,p,q)"
proof -
  obtain z where z: "z\<in>cliques(X,R)" and i: "p\<subseteq>z" and j: "q\<subseteq>z"
    using a unfolding together_def by (simp only: larger_iff, blast)
  show ?thesis by (unfold spans_def, intro ballI impI, rule clique_edge[OF z], erule subsetD[OF i],
    erule subsetD[OF j], assumption)
qed

end
