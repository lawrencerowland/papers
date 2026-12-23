section \<open>Any finite part of a proposed injection can be decided together\<close>
theory Finite_Images imports Vertex_Names
begin

lemma named_in_both:
  assumes u: "undirected(R)" and g: "flexible(X,R)" and a: "injects_into_clique(X,R,b,A)" and n: "n\<in>nat"
  shows "named_so_far(X,A,n,q)\<subseteq>q\<inter>all_outputs(X,A)"
proof (intro subsetI)
  fix x assume z: "x\<in>named_so_far(X,A,n,q)"
  obtain i where x: "x\<in>X" and i: "i\<in>n" and l: "q\<in>A(i,x)" using z unfolding named_so_far_def by blast
  have t: "i\<in>nat" by (rule Ord_trans[OF i n Ord_nat])
  have m: "A(i,x)\<subseteq>principal_part(cliques(X,R),clique_order(X,R),{x})"
    by (rule bspec[OF bspec[OF conjunct1[OF conjunct2[OF conjunct2[OF a[unfolded injects_into_clique_def]]]] t] x])
  have s: "\<langle>q,{x}\<rangle>\<in>clique_order(X,R)" by (rule principal_reflects[OF clique_is_order clique_separative[OF g u]
    clique_one[OF x] subsetD[OF m l]])
  have k: "x\<in>q" using s by (simp add: larger_iff)
  have j: "x\<in>all_outputs(X,A)" by (unfold all_outputs_def, rule UN_I[OF t], use l x in \<open>unfold possible_def, blast\<close>)
  show "x\<in>q\<inter>all_outputs(X,A)" by (rule IntI[OF k j])
qed

lemma new_label:
  assumes a: "injects_into_clique(X,R,b,A)" and n: "n\<in>nat" and x: "x\<in>X" and p: "p\<in>cliques(X,R)" and z: "p\<in>A(n,x)"
    and t: "q\<subseteq>p"
  shows "x\<notin>named_so_far(X,A,n,q)"
proof
  assume y: "x\<in>named_so_far(X,A,n,q)"
  obtain i where i: "i\<in>n" and l: "q\<in>A(i,x)" using y unfolding named_so_far_def by blast
  have j: "i\<in>nat" by (rule Ord_trans[OF i n Ord_nat])
  have k: "i\<noteq>n" using i by (blast elim: mem_irrefl)
  have r: "A(n,x)\<inter>A(i,x)=0" by (rule mp[OF bspec[OF bspec[OF bspec[OF
    conjunct2[OF conjunct2[OF conjunct2[OF a[unfolded injects_into_clique_def]]]] n] j] x] k])
  show False using r z cell_keeps[OF a j x l p t] by blast
qed

lemma label_growth:
  assumes a: "injects_into_clique(X,R,b,A)" and n: "n\<in>nat" and x: "x\<in>X" and p: "p\<in>cliques(X,R)" and z: "p\<in>A(n,x)"
    and t: "q\<subseteq>p" and h: "n \<lesssim> named_so_far(X,A,n,q)"
  shows "succ(n) \<lesssim> named_so_far(X,A,succ(n),p)"
proof -
  have l: "succ(n) \<lesssim> cons(x,named_so_far(X,A,n,q))" unfolding succ_def by (rule cons_lepoll_cong[OF h new_label[OF a n x p z t]])
  have k: "\<And>v i. \<lbrakk>v\<in>X; i\<in>n; q\<in>A(i,v)\<rbrakk> \<Longrightarrow> p\<in>A(i,v)" by (rule cell_keeps[OF a _ _ _ p t], erule Ord_trans[OF _ n Ord_nat], assumption+)
  show ?thesis by (rule lepoll_trans[OF l subset_imp_lepoll], use x z in \<open>unfold named_so_far_def, blast intro: k\<close>)
qed

theorem many_labels:
  assumes a: "injects_into_clique(X,R,b,A)" and t: "b\<in>positives(cliques(X,R),clique_order(X,R))"
    and v: "v\<in>b" and n: "n\<in>nat"
  shows "\<exists>q\<in>b. v\<subseteq>q \<and> n \<lesssim> named_so_far(X,A,n,q)"
using n proof (induct rule: nat_induct)
  case 0
  show ?case by (rule bexI[OF _ v], rule conjI[OF subset_refl empty_lepollI])
next
  case (succ n)
  obtain q where q: "q\<in>b" and h: "v\<subseteq>q" and l: "n \<lesssim> named_so_far(X,A,n,q)" using succ.hyps(2) by blast
  obtain p x where p: "p\<in>b" and s: "q\<subseteq>p" and x: "x\<in>X" and z: "p\<in>A(n,x)" using cell_decide[OF a succ.hyps(1) t q] by blast
  have k: "p\<in>cliques(X,R)" by (rule subsetD[OF pos_sub[OF t] p])
  show ?case by (rule bexI[OF _ p], rule conjI[OF subset_trans[OF h s] label_growth[OF a succ.hyps(1) x k z s l]])
qed

end
