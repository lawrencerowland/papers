theory Clique_Review
  imports Clique_Algebra
begin

lemma review_clique_ccc:
  assumes h: "trace_graph(X,R)"
  shows "req_ccc(cliques(X,R),clique_order(X,R))"
proof (unfold req_ccc_def, intro ballI impI)
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  fix A assume a: "A\<in>Pow(?P)"
    and ac: "\<forall>p\<in>A. \<forall>q\<in>A. together(?P,?r,p,q) \<longrightarrow> p=q"
  obtain E where k: "E \<lesssim> nat" and t: "bridges(?P,?r,A,E)"
    using a h unfolding trace_graph_def by blast
  have f: "\<And>p. p\<in>A \<Longrightarrow> p\<inter>E\<in>Fin(E)"
  proof -
    fix p assume p: "p\<in>A"
    have m: "Finite(p)" by (rule Fin_into_Finite[OF clique_fin[OF subsetD[OF PowD[OF a] p]]])
    show "p\<inter>E\<in>Fin(E)" by (rule Finite_Fin[OF subset_Finite[OF Int_lower1 m] Int_lower2])
  qed
  obtain i where i: "i\<in>inj(Fin(E),nat)" using finite_labels[OF k] unfolding lepoll_def by blast
  show "A \<lesssim> nat"
  proof (rule numbered_by[where C="\<lambda>p n. i`(p\<inter>E)=n"])
    fix p assume p: "p\<in>A"
    show "\<exists>n\<in>nat. i`(p\<inter>E)=n" by (rule bexI[OF refl apply_type[OF inj_is_fun[OF i] f[OF p]]])
  next
    fix p q n assume p: "p\<in>A" and q: "q\<in>A" and "n\<in>nat"
      and x: "i`(p\<inter>E)=n" and y: "i`(q\<inter>E)=n"
    have e: "p\<inter>E=q\<inter>E" by (rule inj_apply_equality[OF i trans[OF x sym[OF y]] f[OF p] f[OF q]])
    obtain v where v: "v\<in>A" and g: "together(?P,?r,v,p)" and j: "together(?P,?r,v,q)"
      using bridge[OF t p q e] by blast
    show "p=q" using ac v g j p q by blast
  qed
qed

lemma review_no_thinning:
  assumes d: "dependent_steps" and h: "trace_graph(X,R)"
  shows "\<not>strong_ccc(cliques(X,R),clique_order(X,R))"
proof
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  let ?D = "?P-{0}"
  assume s: "strong_ccc(?P,?r)"
  have u: "undirected(R)" and a: "flexible(X,R)" using h unfolding trace_graph_def by blast+
  have dense: "req_dense(?P,?r,?D)"
  proof (unfold req_dense_def, rule conjI, blast, intro ballI)
    fix p assume p: "p\<in>?P"
    obtain x where z: "cons(x,p)\<in>?P"
      using avoid_vertices[OF a u empty_subsetI empty_lepollI p] by blast
    have y: "cons(x,p)\<in>?D" using z by simp
    have e: "\<langle>cons(x,p),p\<rangle>\<in>?r" using z p by (simp only: larger_iff, blast)
    show "\<exists>q\<in>?D. \<langle>q,p\<rangle>\<in>?r" using e y by blast
  qed
  have b: "?D\<in>Pow(?P)" by blast
  obtain C where c: "C\<in>Pow(?D)" and k: "C \<lesssim> nat" and m: "predense(?P,?r,C)"
    using mp[OF bspec[OF s[unfolded strong_ccc_def] b] dense_predense[OF clique_is_order dense]] by blast
  have z: "\<And>p. p\<in>C \<Longrightarrow> p\<in>?P" using c by blast
  have t: "(\<Union>p\<in>C. p) \<lesssim> nat"
    by (rule DC_countable_union[OF d k], rule finite_is_countable, rule clique_fin, erule z)
  have i: "(\<Union>p\<in>C. p)\<subseteq>X" using clique_sub[OF z] by blast
  obtain x where x: "x\<in>X-(\<Union>p\<in>C. p)" and e: "\<forall>v\<in>(\<Union>p\<in>C. p). (\<langle>x,v\<rangle>\<in>R \<longleftrightarrow> v\<in>0)"
    using prescribed[OF a i t empty_subsetI] by blast
  have l: "{x}\<in>?P" by (rule clique_one, use x in blast)
  obtain p where p: "p\<in>C" and g: "together(?P,?r,{x},p)" using m l unfolding predense_def by blast
  have live: "p\<noteq>0" using p c by blast
  obtain y where y: "y\<in>p" by (rule not_emptyE[OF live])
  have j: "y\<in>(\<Union>p\<in>C. p)" using p y by blast
  have ne: "x\<noteq>y" using x j by blast
  have "\<langle>x,y\<rangle>\<in>R" using together_span[OF g] ne y unfolding spans_def by blast
  thus False using bspec[OF e j] by simp
qed

lemma review_reverse_wf:
  shows "\<forall>D\<in>Pow(cliques(X,R)). D\<noteq>0 \<longrightarrow>
    (\<exists>p\<in>D. \<forall>q\<in>D. \<langle>p,q\<rangle>\<in>clique_order(X,R) \<longrightarrow> p=q)"
proof (intro ballI impI)
  fix D assume d: "D\<in>Pow(cliques(X,R))" and n: "D\<noteq>0"
  let ?k = "\<mu> k. \<exists>p\<in>D. |p|=k"
  obtain z where z: "z\<in>D" by (rule not_emptyE[OF n])
  have "\<exists>p\<in>D. |p|=?k" by (rule LeastI[where i="|z|"], use z in blast, rule Ord_cardinal)
  then obtain p where p: "p\<in>D" and e: "|p|=?k" by blast
  have f: "Finite(p)" by (rule Fin_into_Finite[OF clique_fin[OF subsetD[OF PowD[OF d] p]]])
  show "\<exists>p\<in>D. \<forall>q\<in>D. \<langle>p,q\<rangle>\<in>clique_order(X,R) \<longrightarrow> p=q"
  proof (rule bexI[OF _ p], intro ballI impI)
    fix q assume q: "q\<in>D" and l: "\<langle>p,q\<rangle>\<in>clique_order(X,R)"
    have i: "q\<subseteq>p" using l by (simp only: larger_iff)
    have le: "?k \<le> |q|" by (rule Least_le, use q in blast, rule Ord_cardinal)
    show "p=q"
    proof (rule ccontr)
      assume "p\<noteq>q"
      then obtain x where x: "x\<in>p" and a: "x\<notin>q" using i by blast
      have j: "q\<subseteq>p-{x}" using i a by blast
      have fd: "Finite(p-{x})" by (rule Finite_Diff[OF f])
      obtain r where r: "well_ord(p-{x},r)" using Finite_imp_well_ord[OF fd] by blast
      have h: "|q| \<le> |p-{x}|" by (rule well_ord_lepoll_imp_cardinal_le[OF r subset_imp_lepoll[OF j]])
      have lt: "|q| < |p|" by (rule lt_trans1[OF h Finite_imp_cardinal_Diff[OF f x]])
      have v: "|q| < ?k" by (subst e[symmetric], rule lt)
      show False by (rule lt_irrefl[OF lt_trans2[OF v le]])
    qed
  qed
qed

theorem review_clique_order:
  assumes d: "dependent_steps" and g: "trace_graph(X,R)"
  defines "P \<equiv> cliques(X,R)" and "r \<equiv> clique_order(X,R)"
  shows "request_order(P,r) \<and>
    (\<forall>D\<in>Pow(P). D\<noteq>0 \<longrightarrow> (\<exists>p\<in>D. \<forall>q\<in>D. \<langle>p,q\<rangle>\<in>r \<longrightarrow> p=q)) \<and>
    req_ccc(P,r) \<and> \<not>strong_ccc(P,r)"
  unfolding P_def r_def
  by (rule conjI[OF clique_is_order conjI[OF review_reverse_wf conjI[OF review_clique_ccc[OF g] review_no_thinning[OF d g]]]])
end
