section \<open>A finite subcover using a relocated exclusion list\<close>
theory Compact_Cliques imports Clique_Windows
begin

definition last_cliques :: "[i,i]\<Rightarrow>o" where
  "last_cliques(P,E) \<equiv> \<forall>A\<in>Pow(P\<inter>Pow(E)). A\<noteq>0 \<longrightarrow> (\<exists>p\<in>A. \<forall>q\<in>A. p\<subseteq>q \<longrightarrow> p=q)"

definition transported_cover :: "[i,i,i,i,i]\<Rightarrow>o" where
  "transported_cover(X,P,R,E,C) \<equiv> \<forall>p\<in>P\<inter>Pow(E). \<forall>H\<in>Fin(X-p).
   (\<exists>U\<in>C. window(P,p,H)\<subseteq>U) \<longrightarrow>
   (\<exists>G\<in>Fin(X-p). G\<inter>E=H\<inter>E \<and> no_cross(R,H-E,G-E) \<and> (\<exists>V\<in>C. window(P,p,G)\<subseteq>V))"

definition cover_supports :: "[i,i,i]\<Rightarrow>o" where
  "cover_supports(X,R,C) \<equiv> \<exists>E\<in>Pow(X). last_cliques(cliques(X,R),E) \<and>
       transported_cover(X,cliques(X,R),R,E,C)"

lemma two_windows:
  assumes e: "transported_cover(X,cliques(X,R),R,E,C)"
    and l: "p\<in>cliques(X,R)\<inter>Pow(E)" and h: "H\<in>Fin(X-p)"
    and u: "U\<in>C" "window(cliques(X,R),p,H)\<subseteq>U"
    and d: "D\<in>Fin(C)" "\<forall>x\<in>H\<inter>E. inside_cone(cliques(X,R),cons(x,p))\<subseteq>\<Union>D"
  shows "finite_cover(C,inside_cone(cliques(X,R),p))"
proof -
  let ?P = "cliques(X,R)"
  have i: "\<exists>U\<in>C. window(?P,p,H)\<subseteq>U" by (rule bexI[OF _ u(1)], rule u(2))
  obtain G V where g: "G\<inter>E=H\<inter>E" "no_cross(R,H-E,G-E)" and v: "V\<in>C" "window(?P,p,G)\<subseteq>V"
    using mp[OF bspec[OF bspec[OF e[unfolded transported_cover_def] l] h] i] by blast
  let ?L = "cons(U,cons(V,D))"
  have f: "?L\<in>Fin(C)" by (rule Fin.consI[OF u(1) Fin.consI[OF v(1) d(1)]])
  show ?thesis
  proof (unfold finite_cover_def, rule bexI[OF _ f], rule subsetI)
    fix t assume t: "t\<in>inside_cone(?P,p)"
    have z: "t\<in>?P" "p\<subseteq>t" using t unfolding inside_cone_def by blast+
    show "t\<in>\<Union>?L"
    proof (cases "t\<inter>(H\<inter>E)=0")
      case True
      have "t\<in>window(?P,p,H)\<union>window(?P,p,G)" by (rule exclude_both[OF z g(2) g(1) True])
      then show ?thesis using u(2) v(2) by blast
    next
      case False
      obtain x where x: "x\<in>t" "x\<in>H\<inter>E" using False by blast
      have "t\<in>inside_cone(?P,cons(x,p))" using z x(1) unfolding inside_cone_def by blast
      then have "t\<in>\<Union>D" by (rule subsetD[OF bspec[OF d(2) x(2)]])
      then show ?thesis by blast
    qed
  qed
qed

theorem clique_compact:
  assumes a: "cliques(X,R)\<subseteq>\<Union>C" and o: "\<forall>U\<in>C. window_open(X,cliques(X,R),U)"
    and s: "cover_supports(X,R,C)"
  shows "finite_cover(C,cliques(X,R))"
proof (rule ccontr)
  let ?P = "cliques(X,R)"
  assume k: "\<not>finite_cover(C,?P)"
  obtain E where b: "last_cliques(?P,E)" and e: "transported_cover(X,?P,R,E,C)"
    using s unfolding cover_supports_def by blast
  let ?A = "{p\<in>?P\<inter>Pow(E). \<not>finite_cover(C,inside_cone(?P,p))}"
  have i: "inside_cone(?P,0)=?P" unfolding inside_cone_def by blast
  have z: "0\<in>?A" using clique_empty[of X R] k i by auto
  have y: "?A\<in>Pow(?P\<inter>Pow(E))" by blast
  obtain p where j: "p\<in>?A" and m: "\<forall>q\<in>?A. p\<subseteq>q \<longrightarrow> p=q"
    using mp[OF bspec[OF b[unfolded last_cliques_def] y] not_emptyI[OF z]] by blast
  have l: "p\<in>?P\<inter>Pow(E)" and n: "\<not>finite_cover(C,inside_cone(?P,p))" using j by blast+
  obtain U where u: "U\<in>C" "p\<in>U" using subsetD[OF a IntD1[OF l]] by blast
  obtain H where h: "H\<in>Fin(X-p)" "window(?P,p,H)\<subseteq>U"
    using bspec[OF conjunct2[OF bspec[OF o u(1), unfolded window_open_def]] u(2)] by blast
  have r: "\<And>x. x\<in>H\<inter>E \<Longrightarrow> finite_cover(C,inside_cone(?P,cons(x,p)))"
  proof -
    fix x assume x: "x\<in>H\<inter>E"
    show "finite_cover(C,inside_cone(?P,cons(x,p)))"
    proof (rule ccontr)
      assume v: "\<not>finite_cover(C,inside_cone(?P,cons(x,p)))"
      have w: "inside_cone(?P,cons(x,p))\<noteq>0"
        proof
        assume k: "inside_cone(?P,cons(x,p))=0"
        have "finite_cover(C,inside_cone(?P,cons(x,p)))"
          by (unfold finite_cover_def, rule bexI[where x=0], simp_all add: k)
        then show False by (rule notE[OF v])
      qed
      obtain t where t: "t\<in>?P" "cons(x,p)\<subseteq>t" using w unfolding inside_cone_def by blast
      have c: "cons(x,p)\<in>?P" by (rule subclique[OF t])
      have q: "cons(x,p)\<in>?A" using v c x l by blast
      have b: "p=cons(x,p)" by (rule mp[OF bspec[OF m q]], blast)
      have "x\<in>p" by (subst b, simp)
      then show False using x FinD[OF h(1)] by blast
    qed
  qed
  have j: "H\<inter>E\<in>Fin(X-p)" by (rule Fin_subset[OF Int_lower1 h(1)])
  obtain D where d: "D\<in>Fin(C)" "\<forall>x\<in>H\<inter>E. inside_cone(?P,cons(x,p))\<subseteq>\<Union>D"
    using combine_covers[where A="\<lambda>x. inside_cone(?P,cons(x,p))", OF j r] by blast
  show False by (rule notE[OF n two_windows[OF e l h(1) u(1) h(2) d]])
qed

end
