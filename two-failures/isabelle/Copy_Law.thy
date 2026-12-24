section \<open>One law for all finite observations of the graph\<close>
theory Copy_Law imports Clique_Space
begin

text \<open>D is arbitrary. Only its restriction to pairs of finite subsets
  is read. The first entry lies in the support. The second can be
  copied with all or none of the exterior edges to a finite test B.\<close>

definition positive_copy :: "[i,i,i,i,i,i,i]\<Rightarrow>o" where
  "positive_copy(X,R,E,D,p,H,B) \<equiv> \<exists>G\<in>Fin(X). \<langle>p,G\<rangle>\<in>D \<and>
     G\<inter>E=H\<inter>E \<and> spans(R,G-E,B-E)"

definition negative_copy :: "[i,i,i,i,i,i,i]\<Rightarrow>o" where
  "negative_copy(X,R,E,D,p,H,B) \<equiv> \<exists>G\<in>Fin(X). \<langle>p,G\<rangle>\<in>D \<and>
     G\<inter>E=H\<inter>E \<and> no_cross(R,B-E,G-E)"

definition copies_over :: "[i,i,i,i]\<Rightarrow>o" where
  "copies_over(X,R,E,D) \<equiv> \<forall>p\<in>Fin(E). \<forall>H\<in>Fin(X). \<langle>p,H\<rangle>\<in>D \<longrightarrow> (\<forall>B\<in>Fin(X).
      positive_copy(X,R,E,D,p,H,B) \<and> negative_copy(X,R,E,D,p,H,B))"

definition copy_law :: "[i,i]\<Rightarrow>o" where
  "copy_law(X,R) \<equiv> \<forall>D. \<exists>E\<in>Pow(X). E \<lesssim> nat \<and>
       last_cliques(cliques(X,R),E) \<and> copies_over(X,R,E,D)"

lemma take_support:
  assumes c: "copy_law(X,R)"
  obtains E where "E\<subseteq>X" "E \<lesssim> nat" "last_cliques(cliques(X,R),E)" "copies_over(X,R,E,D)"
  using spec[OF c[unfolded copy_law_def], of D] by blast

lemma get_positive:
  assumes c: "copies_over(X,R,E,D)" and p: "p\<in>Fin(E)" and h: "H\<in>Fin(X)"
    and d: "\<langle>p,H\<rangle>\<in>D" and b: "B\<in>Fin(X)"
  shows "positive_copy(X,R,E,D,p,H,B)"
  by (rule conjunct1[OF bspec[OF mp[OF bspec[OF bspec[OF c[unfolded copies_over_def] p] h] d] b]])

lemma get_negative:
  assumes c: "copies_over(X,R,E,D)" and p: "p\<in>Fin(E)" and h: "H\<in>Fin(X)"
    and d: "\<langle>p,H\<rangle>\<in>D" and b: "B\<in>Fin(X)"
  shows "negative_copy(X,R,E,D,p,H,B)"
  by (rule conjunct2[OF bspec[OF mp[OF bspec[OF bspec[OF c[unfolded copies_over_def] p] h] d] b]])

lemma terminal_implies_finite:
  assumes l: "last_cliques(cliques(X,R),E)" and s: "E\<subseteq>X"
  shows "ends_locally(R,E)"
proof (unfold ends_locally_def, intro ballI impI)
  fix A assume a: "A\<in>Pow(E)" and t: "all_edges(R,A)"
  have k: "Fin(A)\<subseteq>cliques(X,R)\<inter>Pow(E)"
  proof
    fix p assume p: "p\<in>Fin(A)"
    have f: "p\<in>Fin(X)" by (rule subsetD[OF Fin_mono[OF subset_trans[OF PowD[OF a] s]] p])
    have b: "all_edges(R,p)" by (rule edges_part[OF t FinD[OF p]])
    have "p\<in>cliques(X,R)" by (unfold cliques_def, rule CollectI[OF f], rule b[unfolded all_edges_def])
    then show "p\<in>cliques(X,R)\<inter>Pow(E)" using a FinD[OF p] by blast
  qed
  have n: "Fin(A)\<noteq>0" by (rule not_emptyI[OF Fin.emptyI])
  obtain p where p: "p\<in>Fin(A)" "\<forall>q\<in>Fin(A). p\<subseteq>q \<longrightarrow> p=q"
    using mp[OF bspec[OF l[unfolded last_cliques_def] PowI[OF k]] n] by blast
  have "A\<subseteq>p"
  proof
    fix x assume x: "x\<in>A"
    have b: "p\<subseteq>cons(x,p)" by blast
    have eq: "p=cons(x,p)" by (rule mp[OF bspec[OF p(2) Fin.consI[OF x p(1)]] b])
    show "x\<in>p" by (rule subsetD[OF equalityD2[OF eq]], simp)
  qed
  then show "Finite(A)" by (rule subset_Finite[OF _ Fin_into_Finite[OF p(1)]])
qed

theorem copies_give_twins:
  assumes c: "copy_law(X,R)"
  shows "exterior_twins(X,R)"
proof (unfold exterior_twins_def, rule ballI)
  fix A assume a: "A\<in>Pow(X)"
  let ?D = "{0}\<times>{{x}. x\<in>A}"
  obtain E where e: "E\<subseteq>X" "last_cliques(cliques(X,R),E)" "copies_over(X,R,E,?D)"
    by (rule take_support[OF c, where D="?D"], blast)
  show "\<exists>E\<in>Pow(X). ends_locally(R,E) \<and> (\<forall>x\<in>A-E. \<exists>y\<in>A. x\<noteq>y \<and> \<langle>x,y\<rangle>\<notin>R)"
  proof (rule bexI[OF _ PowI[OF e(1)]], rule conjI[OF terminal_implies_finite[OF e(2,1)]], rule ballI)
    fix x assume x: "x\<in>A-E"
    have b: "{x}\<in>Fin(X)" using x a by auto
    have d: "\<langle>0,{x}\<rangle>\<in>?D" using x by auto
    obtain G where g: "\<langle>0,G\<rangle>\<in>?D" "G\<inter>E={x}\<inter>E" "no_cross(R,{x}-E,G-E)"
      using get_negative[OF e(3) Fin.emptyI b d b] unfolding negative_copy_def by blast
    obtain y where y: "y\<in>A" "G={y}" using g(1) by auto
    have m: "y\<in>G" using y(2) by simp
    have k: "y\<in>G-E" using equalityD1[OF g(2)] x m by blast
    have w: "x\<in>{x}-E" using x by blast
    show "\<exists>y\<in>A. x\<noteq>y \<and> \<langle>x,y\<rangle>\<notin>R"
      by (rule bexI[OF _ y(1)], rule bspec[OF bspec[OF g(3)[unfolded no_cross_def] w] k])
  qed
qed

end
