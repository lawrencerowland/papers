section \<open>One vertex decides an entire family of answers\<close>
theory One_Vertex imports Trace_Bridge
begin

text \<open>In the application D(i) is the dense domain deciding entry i.
  The labels f(i,u) are ground values. A single countable E is required
  for all the bridge statements. The construction of E for an ordinal
  family, and the forcing interpretation, are external arguments.\<close>

lemma fixed_trace:
  assumes a: "flexible(X,R)" and u: "undirected(R)" and e: "E\<subseteq>X" and k: "E \<lesssim> nat"
    and p: "p\<in>cliques(X,R)"
  shows "\<exists>q\<in>cliques(X,R). p\<subseteq>q \<and> (\<forall>s\<in>cliques(X,R). q\<subseteq>s \<longrightarrow> s\<inter>E=p\<inter>E)"
proof -
  obtain x where x: "x\<in>X-(E\<union>p)" and b: "cons(x,p)\<in>cliques(X,R)" and d: "\<forall>y\<in>E-p. \<langle>x,y\<rangle>\<notin>R"
    using avoid_vertices[OF a u e k p] by blast
  show ?thesis
  proof (rule bexI[OF _ b], intro conjI ballI impI)
    show "p\<subseteq>cons(x,p)" by blast
  next
    fix s assume s: "s\<in>cliques(X,R)" and t: "cons(x,p)\<subseteq>s"
    have "\<And>y. \<lbrakk>y\<in>s; y\<in>E; y\<notin>p\<rbrakk> \<Longrightarrow> False"
    proof -
      fix y assume y: "y\<in>s" "y\<in>E" "y\<notin>p"
      have h: "\<langle>x,y\<rangle>\<in>R" by (rule clique_edge[OF s _ y(1)], use x t y(2) in \<open>blast+\<close>)
      show False using h d y by blast
    qed
    then show "s\<inter>E=p\<inter>E" using t by blast
  qed
qed

theorem decide_together:
  assumes a: "flexible(X,R)" and u: "undirected(R)" and e: "E\<subseteq>X" and k: "E \<lesssim> nat"
    and p: "p\<in>cliques(X,R)"
    and d: "\<And>i s. \<lbrakk>i\<in>I; s\<in>cliques(X,R); p\<subseteq>s\<rbrakk> \<Longrightarrow> \<exists>t\<in>D(i). t\<in>cliques(X,R) \<and> s\<subseteq>t"
    and b: "\<And>i. i\<in>I \<Longrightarrow> bridges(cliques(X,R),clique_order(X,R),D(i),E)"
    and f: "\<And>i t v. \<lbrakk>i\<in>I; t\<in>D(i); v\<in>D(i); together(cliques(X,R),clique_order(X,R),t,v)\<rbrakk> \<Longrightarrow> f(i,t)=f(i,v)"
  shows "\<exists>q\<in>cliques(X,R). p\<subseteq>q \<and> (\<forall>i\<in>I. \<exists>z. \<forall>t\<in>D(i). t\<in>cliques(X,R) \<and> q\<subseteq>t \<longrightarrow> f(i,t)=z)"
proof -
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  obtain q where q: "q\<in>?P" and g: "p\<subseteq>q" and h: "\<forall>s\<in>?P. q\<subseteq>s \<longrightarrow> s\<inter>E=p\<inter>E"
    using fixed_trace[OF a u e k p] by blast
  show ?thesis
  proof (rule bexI[OF _ q], rule conjI[OF g], intro ballI)
    fix i assume i: "i\<in>I"
    obtain v where v: "v\<in>D(i)" and w: "v\<in>?P" and j: "q\<subseteq>v" using d[OF i q g] by blast
    show "\<exists>z. \<forall>t\<in>D(i). t\<in>?P \<and> q\<subseteq>t \<longrightarrow> f(i,t)=z"
    proof (rule exI[of _ "f(i,v)"], intro ballI impI)
      fix t assume t: "t\<in>D(i)" and l: "t\<in>?P \<and> q\<subseteq>t"
      have m: "t\<inter>E=v\<inter>E" by (rule trans[OF mp[OF bspec[OF h conjunct1[OF l]] conjunct2[OF l]] sym[OF mp[OF bspec[OF h w] j]]])
      obtain r where r: "r\<in>D(i)" and c: "together(?P,?r,r,t)" and y: "together(?P,?r,r,v)"
        using bridge[OF b[OF i] t v m] by blast
      show "f(i,t)=f(i,v)" by (rule trans[OF sym[OF f[OF i r t c]] f[OF i r v y]])
    qed
  qed
qed

end
