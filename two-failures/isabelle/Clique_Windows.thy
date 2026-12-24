section \<open>Basic clopen sets on the space of finite cliques\<close>
theory Clique_Windows imports Clique_Supports
begin

definition window :: "[i,i,i]\<Rightarrow>i" where
  "window(P,p,H) \<equiv> {q\<in>P. p\<subseteq>q \<and> q\<inter>H=0}"

definition window_open :: "[i,i,i]\<Rightarrow>o" where
  "window_open(X,P,U) \<equiv> U\<subseteq>P \<and> (\<forall>p\<in>U. \<exists>H\<in>Fin(X-p). window(P,p,H)\<subseteq>U)"

definition inside_cone :: "[i,i]\<Rightarrow>i" where
  "inside_cone(P,p) \<equiv> {q\<in>P. p\<subseteq>q}"

definition finite_cover :: "[i,i]\<Rightarrow>o" where
  "finite_cover(C,A) \<equiv> \<exists>D\<in>Fin(C). A\<subseteq>\<Union>D"

lemma subclique:
  assumes p: "p\<in>cliques(X,R)" and q: "q\<subseteq>p"
  shows "q\<in>cliques(X,R)"
  by (unfold cliques_def, rule CollectI[OF Fin_subset[OF q clique_fin[OF p]]],
      use q p in \<open>unfold cliques_def, blast\<close>)

lemma cone_fits:
  assumes u: "undirected(R)" and a: "flexible(X,R)" and p: "p\<in>cliques(X,R)" and h: "H\<in>Fin(X-p)"
  shows "\<exists>q\<in>cliques(X,R). inside_cone(cliques(X,R),q)\<subseteq>window(cliques(X,R),p,H)"
proof -
  have s: "H\<subseteq>X" using FinD[OF h] by blast
  have l: "H \<lesssim> nat" using countable_plus_finite[OF empty_lepollI h] by simp
  obtain x where x: "x\<in>X-(H\<union>p)" and c: "cons(x,p)\<in>cliques(X,R)" and b: "\<forall>y\<in>H-p. \<langle>x,y\<rangle>\<notin>R"
    using avoid_vertices[OF a u s l p] by blast
  show ?thesis
  proof (rule bexI[OF _ c], unfold inside_cone_def window_def, rule subsetI)
    fix t assume t: "t\<in>{q\<in>cliques(X,R). cons(x,p)\<subseteq>q}"
    have z: "p\<subseteq>t" "x\<in>t" "t\<in>cliques(X,R)" using t by blast+
    have "t\<inter>H=0"
    proof (rule equals0I)
      fix y assume y: "y\<in>t\<inter>H"
      have e: "x\<noteq>y" and f: "y\<in>H-p" using x y FinD[OF h] by blast+
      show False by (rule notE[OF bspec[OF b f] clique_edge[OF z(3) z(2) IntD1[OF y] e]])
    qed
    then show "t\<in>{q\<in>cliques(X,R). p\<subseteq>q \<and> q\<inter>H=0}" using z by blast
  qed
qed

lemma initial_window:
  assumes o: "window_open(X,cliques(X,R),U)" and v: "U\<noteq>0"
    and a: "flexible(X,R)" and u: "undirected(R)"
  shows "\<exists>p\<in>cliques(X,R). inside_cone(cliques(X,R),p)\<subseteq>U"
proof -
  obtain p where p: "p\<in>U" using v by blast
  have c: "p\<in>cliques(X,R)" using p o unfolding window_open_def by blast
  obtain H where h: "H\<in>Fin(X-p)" "window(cliques(X,R),p,H)\<subseteq>U"
    using bspec[OF conjunct2[OF o[unfolded window_open_def]] p] by blast
  obtain q where q: "q\<in>cliques(X,R)" "inside_cone(cliques(X,R),q)\<subseteq>window(cliques(X,R),p,H)"
    using cone_fits[OF u a c h(1)] by blast
  show ?thesis by (rule bexI[OF _ q(1)], rule subset_trans[OF q(2) h(2)])
qed

lemma exclude_both:
  assumes p: "t\<in>cliques(X,R)" and z: "p\<subseteq>t"
    and a: "no_cross(R,H-E,G-E)" and w: "G\<inter>E=H\<inter>E"
    and n: "t\<inter>(H\<inter>E)=0"
  shows "t\<in>window(cliques(X,R),p,H) \<union> window(cliques(X,R),p,G)"
proof (rule ccontr)
  assume l: "t\<notin>window(cliques(X,R),p,H) \<union> window(cliques(X,R),p,G)"
  have nh: "t\<inter>H\<noteq>0" and ng: "t\<inter>G\<noteq>0" using p z l unfolding window_def by blast+
  have q: "t\<inter>(G\<inter>E)=0" by (simp only: w n)
  obtain x where x: "x\<in>t" "x\<in>H-E" using nh n by blast
  obtain y where y: "y\<in>t" "y\<in>G-E" using ng q by blast
  have b: "x\<noteq>y \<and> \<langle>x,y\<rangle>\<notin>R" by (rule bspec[OF bspec[OF a[unfolded no_cross_def] x(2)] y(2)])
  show False by (rule notE[OF conjunct2[OF b] clique_edge[OF p x(1) y(1) conjunct1[OF b]]])
qed

lemma combine_covers:
  assumes a: "H\<in>Fin(X)" and h: "\<And>x. x\<in>H \<Longrightarrow> finite_cover(C,A(x))"
  shows "\<exists>D\<in>Fin(C). \<forall>x\<in>H. A(x)\<subseteq>\<Union>D"
using a h proof (induct rule: Fin_induct)
  case 0
  show ?case by (rule bexI[where x=0], simp_all)
next
  case (cons x H)
  obtain D where d: "D\<in>Fin(C)" "\<forall>y\<in>H. A(y)\<subseteq>\<Union>D" using cons.hyps(4) cons.prems by blast
  obtain F where f: "F\<in>Fin(C)" "A(x)\<subseteq>\<Union>F" using cons.prems[of x] unfolding finite_cover_def by blast
  show ?case by (rule bexI[OF _ Fin_UnI[OF d(1) f(1)]], use d(2) f(2) in blast)
qed

end
