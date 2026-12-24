section \<open>Two graphs with tags and codes\<close>
theory Tagged_Vertices imports Clique_Order Finite_Labels
begin

text \<open>A vertex carries a natural tag t and a code h in A. Only pairs
  with different tags may belong to both edge relations. At any unused
  tag, a prescribed code can be realised with edges of both colours to
  the vertices used so far. The product conditions are pairs of cliques.\<close>

definition tag_request :: "[i,i,i,i,i]\<Rightarrow>i" where
  "tag_request(X,R,S,h,a) \<equiv> {p\<in>cliques(X,R)\<times>cliques(X,S). \<exists>x\<in>fst(p)\<inter>snd(p). h`x=a}"

definition double_edges :: "[i,i,i,i,i,i]\<Rightarrow>o" where
  "double_edges(X,R,S,t,h,A) \<equiv> \<forall>F\<in>Fin(X). \<forall>n\<in>nat. n\<notin>{t`y. y\<in>F} \<longrightarrow>
      (\<forall>a\<in>A. \<exists>x\<in>X-F. t`x=n \<and> h`x=a \<and> (\<forall>y\<in>F. \<langle>x,y\<rangle>\<in>R\<inter>S))"

definition aligned_pairs :: "[i,i,i,i]\<Rightarrow>o" where
  "aligned_pairs(X,R,S,G) \<equiv> G\<subseteq>cliques(X,R)\<times>cliques(X,S) \<and>
    (\<forall>p\<in>G. \<forall>q\<in>G. fst(p)\<union>fst(q)\<in>cliques(X,R) \<and> snd(p)\<union>snd(q)\<in>cliques(X,S))"

lemma unused_tag:
  assumes f: "F\<in>Fin(X)"
  shows "\<exists>n\<in>nat. n\<notin>{t`y. y\<in>F}"
proof -
  have b: "Finite({t`y. y\<in>F})" by (rule Finite_RepFun[OF Fin_into_Finite[OF f]])
  have "\<not>nat\<subseteq>{t`y. y\<in>F}" by (intro notI, rule notE[OF nat_not_Finite], erule subset_Finite[OF _ b])
  then show ?thesis by blast
qed

theorem tag_dense:
  assumes g: "double_edges(X,R,S,t,h,A)" and u: "undirected(R)" and v: "undirected(S)"
    and p: "p\<in>cliques(X,R)" and q: "q\<in>cliques(X,S)" and a: "a\<in>A"
  shows "\<exists>r\<in>tag_request(X,R,S,h,a). p\<subseteq>fst(r) \<and> q\<subseteq>snd(r)"
proof -
  have f: "p\<union>q\<in>Fin(X)" by (rule Fin_UnI[OF clique_fin[OF p] clique_fin[OF q]])
  obtain n where n: "n\<in>nat" and m: "n\<notin>{t`y. y\<in>p\<union>q}" using unused_tag[OF f, of t] by blast
  obtain x where x: "x\<in>X-(p\<union>q)" and c: "h`x=a" and d: "\<forall>y\<in>p\<union>q. \<langle>x,y\<rangle>\<in>R\<inter>S"
    using bspec[OF mp[OF bspec[OF bspec[OF g[unfolded double_edges_def] f] n] m] a] by blast
  have b: "cons(x,p)\<in>cliques(X,R)" by (rule add_one_vertex[OF u p DiffD1[OF x]], use d in blast)
  have e: "cons(x,q)\<in>cliques(X,S)" by (rule add_one_vertex[OF v q DiffD1[OF x]], use d in blast)
  have r: "\<langle>cons(x,p),cons(x,q)\<rangle>\<in>tag_request(X,R,S,h,a)"
    by (unfold tag_request_def, rule CollectI[OF SigmaI[OF b e]], rule bexI[of _ x], simp_all add: c)
  show ?thesis by (rule bexI[OF _ r], auto)
qed

lemma common_tag:
  assumes l: "aligned_pairs(X,R,S,G)" and s: "\<And>x y. \<lbrakk>\<langle>x,y\<rangle>\<in>R\<inter>S; t`x=t`y\<rbrakk> \<Longrightarrow> x=y"
    and p: "p\<in>G" and q: "q\<in>G" and x: "x\<in>fst(p)\<inter>snd(p)" and y: "y\<in>fst(q)\<inter>snd(q)" and t: "t`x=t`y"
  shows "x=y"
proof (rule ccontr)
  assume z: "x\<noteq>y"
  have b: "fst(p)\<union>fst(q)\<in>cliques(X,R) \<and> snd(p)\<union>snd(q)\<in>cliques(X,S)"
    by (rule bspec[OF bspec[OF conjunct2[OF l[unfolded aligned_pairs_def]] p] q])
  have a: "\<langle>x,y\<rangle>\<in>R" by (rule clique_edge[OF conjunct1[OF b] _ _ z], use x y in \<open>blast+\<close>)
  have d: "\<langle>x,y\<rangle>\<in>S" by (rule clique_edge[OF conjunct2[OF b] _ _ z], use x y in \<open>blast+\<close>)
  show False by (rule notE[OF z s[OF IntI[OF a d] t]])
qed

theorem old_cardinal:
  assumes t: "t\<in>X->nat" and l: "aligned_pairs(X,R,S,G)"
    and s: "\<And>x y. \<lbrakk>\<langle>x,y\<rangle>\<in>R\<inter>S; t`x=t`y\<rbrakk> \<Longrightarrow> x=y"
    and m: "\<And>a. a\<in>A \<Longrightarrow> G\<inter>tag_request(X,R,S,h,a)\<noteq>0"
  shows "A \<lesssim> nat"
proof -
  let ?C = "\<lambda>a n. \<exists>p\<in>G. \<exists>x\<in>fst(p)\<inter>snd(p). h`x=a \<and> t`x=n"
  show ?thesis
  proof (rule numbered_by[where C="?C"])
    fix a assume a: "a\<in>A"
    obtain p where p: "p\<in>G" and r: "p\<in>tag_request(X,R,S,h,a)" using m[OF a] by blast
    obtain x where x: "x\<in>fst(p)\<inter>snd(p)" and j: "h`x=a" using r unfolding tag_request_def by blast
    have b: "fst(p)\<in>cliques(X,R)" using r unfolding tag_request_def by auto
    have k: "t`x\<in>nat" by (rule apply_type[OF t subsetD[OF clique_sub[OF b] IntD1[OF x]]])
    show "\<exists>n\<in>nat. ?C(a,n)" by (rule bexI[OF _ k], rule bexI[OF _ p], rule bexI[OF _ x], simp add: j)
  next
    fix a b n assume "a\<in>A" "b\<in>A" "n\<in>nat" and j: "?C(a,n)" and k: "?C(b,n)"
    obtain p x where p: "p\<in>G" and x: "x\<in>fst(p)\<inter>snd(p)" and i: "h`x=a" and e: "t`x=n" using j by blast
    obtain q y where q: "q\<in>G" and y: "y\<in>fst(q)\<inter>snd(q)" and o: "h`y=b" and f: "t`y=n" using k by blast
    have "x=y" by (rule common_tag[OF l s p q x y trans[OF e sym[OF f]]])
    then show "a=b" using i o by simp
  qed
qed

end
