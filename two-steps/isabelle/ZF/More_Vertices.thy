section \<open>Dense open sets asking for more vertices\<close>
theory More_Vertices imports Countable_Picks
begin

definition many_vertices :: "[i,i,i]\<Rightarrow>i" where
  "many_vertices(X,R,n) \<equiv> {p\<in>cliques(X,R). n \<lesssim> p}"

definition large_regions :: "[i,i,i]\<Rightarrow>i" where
  "large_regions(X,R,n) \<equiv> part_request(cliques(X,R),clique_order(X,R),many_vertices(X,R,n))"

definition forced_set :: "[i,i]\<Rightarrow>i" where
  "forced_set(X,B) \<equiv> {x\<in>X. \<forall>q\<in>B. x\<in>q}"

lemma many_dense:
  assumes u: "undirected(R)" and a: "flexible(X,R)" and n: "n\<in>nat"
  shows "req_dense(cliques(X,R),clique_order(X,R),many_vertices(X,R,n))"
proof -
  have h: "\<And>p. p\<in>cliques(X,R) \<Longrightarrow> \<exists>q\<in>cliques(X,R). p\<subseteq>q \<and> n \<lesssim> q"
  proof -
    fix p assume p: "p\<in>cliques(X,R)"
    show "\<exists>q\<in>cliques(X,R). p\<subseteq>q \<and> n \<lesssim> q"
    using n proof (induct rule: nat_induct)
      case 0
      show ?case by (rule bexI[OF _ p], rule conjI[OF subset_refl empty_lepollI])
    next
      case (succ n)
      obtain q where q: "q\<in>cliques(X,R)" and e: "p\<subseteq>q" and f: "n \<lesssim> q" using succ.hyps(2) by blast
      obtain x where x: "x\<in>X-(0\<union>q)" and i: "cons(x,q)\<in>cliques(X,R)"
        using avoid_vertices[OF a u empty_subsetI empty_lepollI q] by blast
      have y: "x\<notin>q" using x by blast
      have t: "succ(n) \<lesssim> cons(x,q)" unfolding succ_def by (rule cons_lepoll_cong[OF f y])
      show ?case by (rule bexI[OF _ i], use t e in blast)
    qed
  qed
  show ?thesis by (unfold req_dense_def many_vertices_def, simp only: larger_iff, blast dest: h)
qed

lemma large_dense:
  assumes u: "undirected(R)" and a: "flexible(X,R)" and n: "n\<in>nat"
  defines "C \<equiv> positives(cliques(X,R),clique_order(X,R))"
  shows "req_dense(C,incl_order(C),large_regions(X,R,n)) \<and> req_open(C,incl_order(C),large_regions(X,R,n))"
  by (unfold C_def large_regions_def, rule conjI[OF part_is_dense[OF clique_is_order many_dense[OF u a n]] parts_open])

lemma large_positive:
  assumes b: "B\<in>large_regions(X,R,n)"
  shows "B\<in>positives(cliques(X,R),clique_order(X,R))"
  using b unfolding large_regions_def part_request_def by blast

lemma forces_finite:
  assumes b: "B\<in>positives(cliques(X,R),clique_order(X,R))"
  shows "forced_set(X,B)\<in>Fin(X)"
proof -
  obtain q where q: "q\<in>B" by (rule not_emptyE[OF pos_live[OF b]])
  have h: "q\<in>Fin(X)" by (rule clique_fin[OF subsetD[OF pos_sub[OF b] q]])
  show ?thesis by (rule Fin_subset[OF _ h], use q in \<open>unfold forced_set_def, blast\<close>)
qed

lemma forces_many:
  assumes u: "undirected(R)" and a: "flexible(X,R)" and b: "B\<in>large_regions(X,R,n)"
  shows "n \<lesssim> forced_set(X,B)"
proof -
  obtain p where p: "p\<in>cliques(X,R)" and k: "n \<lesssim> p" and s: "B\<subseteq>principal_part(cliques(X,R),clique_order(X,R),p)"
    using b unfolding large_regions_def part_request_def many_vertices_def by blast
  have i: "\<And>q. q\<in>B \<Longrightarrow> p\<subseteq>q"
  proof -
    fix q assume q: "q\<in>B"
    have "\<langle>q,p\<rangle>\<in>clique_order(X,R)"
      by (rule principal_reflects[OF clique_is_order clique_separative[OF a u] p subsetD[OF s q]])
    then show "p\<subseteq>q" by (simp only: larger_iff)
  qed
  have h: "p\<subseteq>forced_set(X,B)" using clique_sub[OF p] by (unfold forced_set_def, blast dest: i)
  show ?thesis by (rule lepoll_trans[OF k subset_imp_lepoll[OF h]])
qed

end
