section \<open>A joint statement for regions and points\<close>
theory Copy_Consequences imports Copy_Trace
begin

definition member_windows :: "[i,i,i]\<Rightarrow>i" where
  "member_windows(X,P,C) \<equiv> {z\<in>P\<times>Fin(X). snd(z)\<in>Fin(X-fst(z)) \<and>
         (\<exists>U\<in>C. window(P,fst(z),snd(z))\<subseteq>U)}"

lemma member_windows_iff:
  "\<langle>p,H\<rangle>\<in>member_windows(X,P,C) \<longleftrightarrow> p\<in>P \<and> H\<in>Fin(X) \<and> H\<in>Fin(X-p) \<and>
       (\<exists>U\<in>C. window(P,p,H)\<subseteq>U)"
  by (simp add: member_windows_def)

theorem copies_give_cover:
  assumes c: "copy_law(X,R)"
  shows "cover_supports(X,R,C)"
proof -
  let ?P = "cliques(X,R)"
  let ?D = "member_windows(X,?P,C)"
  obtain E where e: "E\<subseteq>X" "last_cliques(?P,E)" "copies_over(X,R,E,?D)"
    by (rule take_support[OF c, where D="?D"], blast)
  have h: "transported_cover(X,?P,R,E,C)"
  proof (unfold transported_cover_def, intro ballI impI)
    fix p H assume p: "p\<in>?P\<inter>Pow(E)" and s: "H\<in>Fin(X-p)" and a: "\<exists>U\<in>C. window(?P,p,H)\<subseteq>U"
    have k: "p\<in>?P" and i: "p\<subseteq>E" using p by blast+
    have v: "p\<in>Fin(E)" by (rule Finite_Fin[OF Fin_into_Finite[OF clique_fin[OF k]] i])
    have t: "H\<in>Fin(X)" by (rule subsetD[OF Fin_mono[OF Diff_subset] s])
    have d: "\<langle>p,H\<rangle>\<in>?D" by (rule iffD2[OF member_windows_iff], rule conjI[OF k conjI[OF t conjI[OF s a]]])
    obtain G where b: "\<langle>p,G\<rangle>\<in>?D" "G\<inter>E=H\<inter>E" "no_cross(R,H-E,G-E)"
      using get_negative[OF e(3) v t d t] unfolding negative_copy_def by blast
    have y: "G\<in>Fin(X-p)" and j: "\<exists>U\<in>C. window(?P,p,G)\<subseteq>U"
      using b(1)[unfolded member_windows_iff] by blast+
    show "\<exists>G\<in>Fin(X-p). G\<inter>E=H\<inter>E \<and> no_cross(R,H-E,G-E) \<and> (\<exists>V\<in>C. window(?P,p,G)\<subseteq>V)"
      by (rule bexI[OF _ y], rule conjI[OF b(2) conjI[OF b(3) j]])
  qed
  show ?thesis by (unfold cover_supports_def, rule bexI[OF _ PowI[OF e(1)]], rule conjI[OF e(2) h])
qed

theorem graph_consequences:
  fixes P X R
  defines p: "P\<equiv>cliques(X,R)"
  assumes c: "copy_law(X,R)" and a: "flexible(X,R)" and u: "undirected(R)"
  shows "ends_locally(R,X) \<and>
     (\<forall>C. P\<subseteq>\<Union>C \<longrightarrow> (\<forall>U\<in>C. window_open(X,P,U)) \<longrightarrow> finite_cover(C,P)) \<and>
     (\<forall>A. cellular(X,P,A) \<longrightarrow> A \<lesssim> nat) \<and>
     (\<forall>n\<in>nat. window_open(X,P,many_vertices(X,R,n)) \<and>
           (\<forall>U. window_open(X,P,U) \<longrightarrow> U\<noteq>0 \<longrightarrow> U\<inter>many_vertices(X,R,n)\<noteq>0)) \<and>
     (\<not>(\<exists>x. \<forall>n\<in>nat. x\<in>many_vertices(X,R,n))) \<and>
     (\<exists>B Q D. B=regions(cliques(X,R),clique_order(X,R)) \<and> D=size_tests(X,R) \<and>
        region_algebra(cliques(X,R),B) \<and> Q=B-{0} \<and> request_order(Q,incl_order(Q)) \<and>
        req_ccc(Q,incl_order(Q)) \<and> number_dense(Q,incl_order(Q),D) \<and>
        (\<forall>n\<in>nat. req_open(Q,incl_order(Q),D`n)) \<and>
        (\<forall>n\<in>nat. D`succ(n)\<subseteq>D`n) \<and> (\<forall>F. linked_in(Q,incl_order(Q),F) \<longrightarrow> (\<exists>n\<in>nat. F\<inter>(D`n)=0)))"
proof -
  have t: "trace_graph(X,R)" by (rule copies_give_trace[OF c a u])
  have d: "exterior_twins(X,R)" by (rule copies_give_twins[OF c])
  have f: "\<forall>C. P\<subseteq>\<Union>C \<longrightarrow> (\<forall>U\<in>C. window_open(X,P,U)) \<longrightarrow> finite_cover(C,P)"
    unfolding p by (intro allI impI, rule clique_compact[OF _ _ copies_give_cover[OF c]], assumption+)
  have b: "\<forall>A. cellular(X,P,A) \<longrightarrow> A \<lesssim> nat"
    unfolding p by (intro allI impI, rule cellular_countable[OF t], assumption)
  have h: "\<forall>n\<in>nat. window_open(X,P,many_vertices(X,R,n)) \<and>
           (\<forall>U. window_open(X,P,U) \<longrightarrow> U\<noteq>0 \<longrightarrow> U\<inter>many_vertices(X,R,n)\<noteq>0)"
    unfolding p by (intro ballI, erule size_dense_open[OF a u])
  have l: "\<not>(\<exists>x. \<forall>n\<in>nat. x\<in>many_vertices(X,R,n))"
    by (intro notI, erule exE, erule notE[OF nowhere_all_sizes])
  show ?thesis by (rule conjI[OF no_infinite_clique[OF d] conjI[OF f conjI[OF b conjI[OF h
      conjI[OF l boolean_obstruction[OF t d]]]]]])
qed

end
