section \<open>One algebra with countable antichains and no countable thinning\<close>
theory Clique_Algebra imports Two_Steps
begin

definition strong_ccc :: "[i,i]\<Rightarrow>o" where
  "strong_ccc(P,r) \<equiv> \<forall>D\<in>Pow(P). predense(P,r,D) \<longrightarrow> (\<exists>I\<in>Pow(D). I \<lesssim> nat \<and> predense(P,r,I))"

text \<open>Choose n from b before the challenger gives us M. Thus one
  dense row defeats every countable family below this condition.\<close>

definition local_miss :: "[i,i,i]\<Rightarrow>o" where
  "local_miss(P,r,D) \<equiv> \<forall>b\<in>P. \<exists>n\<in>nat. (\<forall>M. M \<lesssim> nat \<longrightarrow> (\<exists>c\<in>P. \<langle>c,b\<rangle>\<in>r \<and> (\<forall>z\<in>M\<inter>(D`n). \<not>together(P,r,c,z))))"

definition requests :: "[i,i]\<Rightarrow>i" where
  "requests(X,R) \<equiv> \<lambda>n\<in>nat. large_regions(X,R,n)"

lemma dense_predense:
  assumes o: "request_order(P,r)" and d: "req_dense(P,r,D)"
  shows "predense(P,r,D)"
proof (unfold predense_def, rule conjI[OF conjunct1[OF d[unfolded req_dense_def]]], intro ballI)
  fix p assume p: "p\<in>P"
  obtain q where q: "q\<in>D" and e: "\<langle>q,p\<rangle>\<in>r" using bspec[OF conjunct2[OF d[unfolded req_dense_def]] p] by blast
  have i: "q\<in>P" by (rule subsetD[OF conjunct1[OF d[unfolded req_dense_def]] q])
  show "\<exists>x\<in>D. together(P,r,p,x)" by (rule bexI[OF _ q], rule together_sym[OF below_together[OF o i e]])
qed

lemma misses_first:
  assumes d: "dependent_steps" and u: "undirected(R)" and a: "flexible(X,R)"
  defines "C \<equiv> positives(cliques(X,R),clique_order(X,R))"
  shows "\<not>strong_ccc(C,incl_order(C))"
proof
  let ?D = "large_regions(X,R,succ(0))"
  assume s: "strong_ccc(C,incl_order(C))"
  have l: "req_dense(C,incl_order(C),?D)" by (unfold C_def, rule conjunct1[OF large_dense[OF u a nat_succI[OF nat_0I]]])
  have i: "?D\<in>Pow(C)" by (rule PowI[OF conjunct1[OF l[unfolded req_dense_def]]])
  have o: "request_order(C,incl_order(C))" by (unfold C_def, rule pos_order[OF clique_is_order])
  obtain I where t: "I\<in>Pow(?D)" and c: "I \<lesssim> nat" and h: "predense(C,incl_order(C),I)"
    using mp[OF bspec[OF s[unfolded strong_ccc_def] i] dense_predense[OF o l]] by blast
  have b: "\<not>succ(0) \<lesssim> 0" by (intro notI, erule succ_lepoll_natE, rule nat_0I)
  obtain q where q: "q\<in>cliques(X,R)" and v: "\<forall>B\<in>I. \<not>together(C,incl_order(C),principal_part(cliques(X,R),clique_order(X,R),q),B)"
    using miss_collection[OF d u a clique_empty b c PowD[OF t]] unfolding C_def by blast
  have y: "principal_part(cliques(X,R),clique_order(X,R),q)\<in>C" unfolding C_def by (rule principal_positive[OF q])
  show False using v bspec[OF conjunct2[OF h[unfolded predense_def]] y] by blast
qed

lemma misses_below:
  assumes d: "dependent_steps" and u: "undirected(R)" and a: "flexible(X,R)"
  defines "C \<equiv> positives(cliques(X,R),clique_order(X,R))"
  shows "local_miss(C,incl_order(C),requests(X,R))"
proof (unfold local_miss_def, rule ballI)
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  fix b assume b: "b\<in>C"
  obtain p where p: "p\<in>b" by (rule not_emptyE[OF pos_live[OF b[unfolded C_def]]])
  have t: "p\<in>?P" by (rule subsetD[OF pos_sub[OF b[unfolded C_def]] p])
  obtain n where n: "n\<in>nat" and f: "p \<approx> n" using Fin_into_Finite[OF clique_fin[OF t]] unfolding Finite_def by blast
  have k: "\<not>succ(n) \<lesssim> p" by (intro notI, erule lepoll_eq_trans[OF _ f, THEN succ_lepoll_natE], rule n)
  show "\<exists>k\<in>nat. \<forall>M. M \<lesssim> nat \<longrightarrow> (\<exists>c\<in>C. \<langle>c,b\<rangle>\<in>incl_order(C) \<and>
       (\<forall>w\<in>M\<inter>(requests(X,R)`k). \<not>together(C,incl_order(C),c,w)))"
  proof (rule bexI[OF _ nat_succI[OF n]], intro allI impI)
    fix M assume m: "M \<lesssim> nat"
    let ?I = "M\<inter>(requests(X,R)`succ(n))"
    have i: "?I \<lesssim> nat" by (rule lepoll_trans[OF subset_imp_lepoll[OF Int_lower1] m])
    have l: "?I\<subseteq>large_regions(X,R,succ(n))" by (simp only: requests_def beta[OF nat_succI[OF n]], rule Int_lower2)
    obtain q where q: "q\<in>?P" and j: "p\<subseteq>q" and v: "\<forall>B\<in>?I. \<not>together(C,incl_order(C),principal_part(?P,?r,q),B)"
      using miss_collection[OF d u a t k i l] unfolding C_def by blast
    have y: "q\<in>b" by (rule region_down[OF clique_is_order pos_region[OF b[unfolded C_def]] q _ p], simp add: larger_iff t q j)
    have z: "principal_part(?P,?r,q)\<in>C" unfolding C_def by (rule principal_positive[OF q])
    have o: "\<langle>principal_part(?P,?r,q),b\<rangle>\<in>incl_order(C)" by (simp add: below_part b z principal_below[OF b[unfolded C_def] y])
    show "\<exists>c\<in>C. \<langle>c,b\<rangle>\<in>incl_order(C) \<and> (\<forall>w\<in>?I. \<not>together(C,incl_order(C),c,w))"
      by (rule bexI[OF _ z], rule conjI[OF o v])
  qed
qed

theorem single_algebra:
  assumes d: "dependent_steps" and h: "trace_graph(X,R)"
  shows "\<exists>P B C D. region_algebra(P,B) \<and> C=B-{0} \<and> request_order(C,incl_order(C)) \<and>
    req_ccc(C,incl_order(C)) \<and> two_steps(C,incl_order(C)) \<and> \<not>strong_ccc(C,incl_order(C)) \<and> number_dense(C,incl_order(C),D) \<and>
    (\<forall>n\<in>nat. req_open(C,incl_order(C),D`n)) \<and> local_miss(C,incl_order(C),D)"
proof -
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  let ?C = "positives(?P,?r)"
  have u: "undirected(R)" and a: "flexible(X,R)" using h unfolding trace_graph_def by blast+
  have i: "?C=regions(?P,?r)-{0}" by (simp add: positives_def)
  have k: "requests(X,R)\<in>nat->Pow(?C)" by (unfold requests_def, rule lam_type, rule PowI, rule subsetI, erule large_positive)
  have q: "number_dense(?C,incl_order(?C),requests(X,R))"
    by (unfold number_dense_def, rule conjI[OF k], intro ballI, unfold requests_def, subst beta, assumption,
      erule large_dense[OF u a, THEN conjunct1])
  have s: "\<forall>n\<in>nat. req_open(?C,incl_order(?C),requests(X,R)`n)"
    by (intro ballI, unfold requests_def, subst beta, assumption, erule large_dense[OF u a, THEN conjunct2])
  show ?thesis by (intro exI, rule conjI[OF complete_algebra[OF clique_is_order]], rule conjI[OF i],
    rule conjI[OF pos_order[OF clique_is_order]], rule conjI[OF completed_ccc[OF h]],
    rule conjI[OF two_step_cover[OF d h]], rule conjI[OF misses_first[OF d u a]],
    rule conjI[OF q conjI[OF s misses_below[OF d u a]]])
qed

end
