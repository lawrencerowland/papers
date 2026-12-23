section \<open>Boolean truth values for a proposed injection into the generic clique\<close>
theory Vertex_Names imports Possible_Values
begin

text \<open>The region A(n,x) is where the name at n equals x. We require
  a join covering the condition b at each n, disjointness down each
  column for injectivity, and the positive assertion of membership
  in the clique. No mixing or choice of a name is used.\<close>

definition injects_into_clique :: "[i,i,i,[i,i]\<Rightarrow>i]\<Rightarrow>o" where
  "injects_into_clique(X,R,b,A) \<equiv>
    (\<forall>n\<in>nat. single_row(cliques(X,R),clique_order(X,R),X,\<lambda>x. A(n,x))) \<and>
    (\<forall>n\<in>nat. b\<subseteq>saturated(cliques(X,R),clique_order(X,R),\<Union>{A(n,x). x\<in>X})) \<and>
    (\<forall>n\<in>nat. \<forall>x\<in>X. A(n,x)\<subseteq>principal_part(cliques(X,R),clique_order(X,R),{x})) \<and>
    (\<forall>n\<in>nat. \<forall>m\<in>nat. \<forall>x\<in>X. m\<noteq>n \<longrightarrow> A(n,x)\<inter>A(m,x)=0)"

definition named_so_far :: "[i,[i,i]\<Rightarrow>i,i,i]\<Rightarrow>i" where
  "named_so_far(X,A,n,q) \<equiv> {x\<in>X. \<exists>i\<in>n. q\<in>A(i,x)}"

definition all_outputs :: "[i,[i,i]\<Rightarrow>i]\<Rightarrow>i" where
  "all_outputs(X,A) \<equiv> (\<Union>i\<in>nat. possible(X,\<lambda>x. A(i,x)))"

lemma cell_region:
  assumes a: "injects_into_clique(X,R,b,A)" and n: "n\<in>nat" and x: "x\<in>X"
  shows "A(n,x)\<in>regions(cliques(X,R),clique_order(X,R))"
  by (rule bspec[OF conjunct1[OF bspec[OF conjunct1[OF a[unfolded injects_into_clique_def]] n, unfolded single_row_def]] x])

lemma cell_keeps:
  assumes a: "injects_into_clique(X,R,b,A)" and n: "n\<in>nat" and x: "x\<in>X"
    and q: "q\<in>A(n,x)" and p: "p\<in>cliques(X,R)" and s: "q\<subseteq>p"
  shows "p\<in>A(n,x)"
proof -
  have e: "q\<in>cliques(X,R)" by (rule subsetD[OF region_sub[OF cell_region[OF a n x]] q])
  show ?thesis by (rule region_down[OF clique_is_order cell_region[OF a n x] p _ q], simp add: larger_iff p e s)
qed

lemma cell_decide:
  assumes a: "injects_into_clique(X,R,b,A)" and n: "n\<in>nat" and t: "b\<in>positives(cliques(X,R),clique_order(X,R))"
    and q: "q\<in>b"
  shows "\<exists>p\<in>b. q\<subseteq>p \<and> (\<exists>x\<in>X. p\<in>A(n,x))"
proof -
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  let ?D = "{A(n,x). x\<in>X}"
  have i: "?D\<subseteq>regions(?P,?r)" by (rule subsetI, erule RepFunE, hypsubst, erule cell_region[OF a n])
  have u: "q\<in>?P" by (rule subsetD[OF pos_sub[OF t] q])
  have h: "b\<subseteq>saturated(?P,?r,\<Union>?D)" by (rule bspec[OF conjunct1[OF conjunct2[OF a[unfolded injects_into_clique_def]]] n])
  obtain p where p: "p\<in>\<Union>?D" and l: "\<langle>p,q\<rangle>\<in>?r" using regular_density[OF clique_is_order i subsetD[OF h q] u req_refl[OF clique_is_order u]] by blast
  have v: "p\<in>?P" and s: "q\<subseteq>p" using l by (simp only: larger_iff)+
  have j: "p\<in>b" by (rule region_down[OF clique_is_order pos_region[OF t] v l q])
  show ?thesis by (rule bexI[OF _ j], rule conjI[OF s], use p in blast)
qed

lemma countable_outputs:
  assumes d: "dependent_steps" and g: "trace_graph(X,R)" and a: "injects_into_clique(X,R,b,A)"
  shows "all_outputs(X,A) \<lesssim> nat"
  by (unfold all_outputs_def, rule DC_countable_union[OF d lepoll_refl], rule count_possible[OF completed_ccc[OF g]],
    erule bspec[OF conjunct1[OF a[unfolded injects_into_clique_def]]])

end
