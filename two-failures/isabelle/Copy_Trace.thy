section \<open>Positive and negative observations yield both obstructions\<close>
theory Copy_Trace imports Copy_Law
begin

lemma spanning_union:
  assumes u: "undirected(R)" and p: "p\<in>cliques(X,R)" and q: "q\<in>cliques(X,R)"
    and h: "spans(R,p,q)"
  shows "together(cliques(X,R),clique_order(X,R),p,q)"
proof -
  have t: "\<forall>x\<in>q. \<forall>y\<in>p. x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R"
  proof (intro ballI impI)
    fix x y assume x: "x\<in>q" and y: "y\<in>p" and n: "x\<noteq>y"
    have r: "y\<noteq>x" using n by blast
    show "\<langle>x,y\<rangle>\<in>R" by (rule undirectedD[OF u mp[OF bspec[OF bspec[OF h[unfolded spans_def] y] x] r]])
  qed
  have b: "p\<union>q\<in>cliques(X,R)"
  proof (unfold cliques_def, rule CollectI[OF Fin_UnI[OF clique_fin[OF p] clique_fin[OF q]]])
    have a: "\<forall>x\<in>p. \<forall>y\<in>p. x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R" by (intro ballI impI, rule clique_edge[OF p], assumption+)
    have d: "\<forall>x\<in>q. \<forall>y\<in>q. x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R" by (intro ballI impI, rule clique_edge[OF q], assumption+)
    show "\<forall>x\<in>p\<union>q. \<forall>y\<in>p\<union>q. x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R" using h[unfolded spans_def] t a d by blast
  qed
  show ?thesis
    by (unfold together_def, rule bexI[OF _ b], simp only: larger_iff, use p q b in blast)
qed

lemma equal_trace_hits:
  assumes u: "undirected(R)" and p: "p\<in>cliques(X,R)" and q: "q\<in>cliques(X,R)"
    and i: "p\<inter>E=q\<inter>E" and a: "spans(R,p-E,B-E)" and b: "q\<subseteq>B"
  shows "together(cliques(X,R),clique_order(X,R),p,q)"
proof (rule spanning_union[OF u p q], unfold spans_def, intro ballI impI)
  fix x y assume x: "x\<in>p" and y: "y\<in>q" and n: "x\<noteq>y"
  show "\<langle>x,y\<rangle>\<in>R"
  proof (cases "x\<in>E")
    case True
    have "x\<in>q" by (rule IntD1, rule subsetD[OF equalityD1[OF i]], rule IntI[OF x True])
    then show ?thesis by (rule clique_edge[OF q _ y n])
  next
    case False
    have l: "x\<in>p-E" using x False by blast
    show ?thesis
    proof (cases "y\<in>E")
      case True
      have "y\<in>p" by (rule IntD1, rule subsetD[OF equalityD2[OF i]], rule IntI[OF y True])
      then show ?thesis by (rule clique_edge[OF p x _ n])
    next
      case False
      have w: "y\<in>B-E" using b y False by blast
      show ?thesis by (rule mp[OF bspec[OF bspec[OF a[unfolded spans_def] l] w] n])
    qed
  qed
qed

lemma copies_give_bridge:
  assumes u: "undirected(R)" and c: "copies_over(X,R,E,{0}\<times>D)" and d: "D\<subseteq>cliques(X,R)"
  shows "bridges(cliques(X,R),clique_order(X,R),D,E)"
proof (unfold bridges_def, intro ballI impI)
  fix p q assume p: "p\<in>D" and q: "q\<in>D" and h: "p\<inter>E=q\<inter>E"
  have f: "p\<in>cliques(X,R)" and k: "q\<in>cliques(X,R)" using d p q by blast+
  have i: "\<langle>0,p\<rangle>\<in>{0}\<times>D" using p by simp
  have a: "positive_copy(X,R,E,{0}\<times>D,0,p,p\<union>q)"
    by (rule get_positive[OF c Fin.emptyI clique_fin[OF f] i Fin_UnI[OF clique_fin[OF f] clique_fin[OF k]]])
  obtain G where g: "\<langle>0,G\<rangle>\<in>{0}\<times>D" "G\<inter>E=p\<inter>E" "spans(R,G-E,(p\<union>q)-E)"
    using a unfolding positive_copy_def by blast
  have j: "G\<in>D" using g(1) by simp
  have z: "G\<in>cliques(X,R)" by (rule subsetD[OF d j])
  show "\<exists>v\<in>D. together(cliques(X,R),clique_order(X,R),v,p) \<and> together(cliques(X,R),clique_order(X,R),v,q)"
    by (rule bexI[OF _ j], rule conjI[OF equal_trace_hits[OF u z f g(2,3) Un_upper1]
      equal_trace_hits[OF u z k trans[OF g(2) h] g(3) Un_upper2]])
qed

theorem copies_give_trace:
  assumes c: "copy_law(X,R)" and a: "flexible(X,R)" and u: "undirected(R)"
  shows "trace_graph(X,R)"
proof (unfold trace_graph_def, rule conjI[OF u conjI[OF a]], rule ballI)
  fix D assume k: "D\<in>Pow(cliques(X,R))"
  obtain E where e: "E\<subseteq>X" "E \<lesssim> nat" "copies_over(X,R,E,{0}\<times>D)"
    by (rule take_support[OF c, where D="{0}\<times>D"], blast)
  show "\<exists>E\<in>Pow(X). E \<lesssim> nat \<and> bridges(cliques(X,R),clique_order(X,R),D,E)"
    by (rule bexI[OF _ PowI[OF e(1)]], rule conjI[OF e(2) copies_give_bridge[OF u e(3) PowD[OF k]]])
qed

end
