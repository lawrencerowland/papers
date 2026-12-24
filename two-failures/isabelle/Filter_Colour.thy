section \<open>What an unbounded filter must supply\<close>
theory Filter_Colour imports Tree_Demands
begin

definition directed_in :: "[i,i]\<Rightarrow>o" where
  "directed_in(P,F) \<equiv> F\<subseteq>P \<and> F\<noteq>0 \<and> (\<forall>p\<in>F. \<forall>q\<in>F. \<exists>u\<in>F. p\<subseteq>u \<and> q\<subseteq>u)"

definition up_closed :: "[i,i]\<Rightarrow>o" where
  "up_closed(P,F) \<equiv> \<forall>p\<in>F. \<forall>q\<in>P. q\<subseteq>p \<longrightarrow> q\<in>F"

definition meets_heights :: "[i,i,i\<Rightarrow>i]\<Rightarrow>o" where
  "meets_heights(F,r,d) \<equiv> \<forall>n\<in>nat. \<exists>p\<in>F. tall(r,p,n,d)"

lemma union_nodes:
  assumes n: "F\<noteq>0" and x: "x\<in>seen(r,\<Union>F)"
  shows "\<exists>p\<in>F. x\<in>seen(r,p)"
  using x n unfolding seen_def by blast

lemma union_palette:
  assumes f: "directed_in(records(T,r,d,J),F)"
  shows "\<Union>F\<subseteq>tokens(T,r) \<and> consistent_bits(\<Union>F) \<and> ancestors(T,seen(r,\<Union>F),J)"
proof -
  have a: "F\<subseteq>records(T,r,d,J)" "F\<noteq>0" "\<forall>p\<in>F. \<forall>q\<in>F. \<exists>u\<in>F. p\<subseteq>u \<and> q\<subseteq>u"
    using f unfolding directed_in_def by auto
  have g: "\<And>p. p\<in>F \<Longrightarrow> p\<subseteq>tokens(T,r) \<and> consistent_bits(p)"
    by (rule conjunct2[OF graphD[OF record_palette[OF subsetD[OF a(1)]]]], assumption)
  have b: "\<Union>F\<subseteq>tokens(T,r)" using g by blast
  have c: "consistent_bits(\<Union>F)"
  proof (unfold consistent_bits_def, intro allI impI notI)
    fix x assume t: "\<langle>x,0\<rangle>\<in>\<Union>F" and v: "\<langle>x,1\<rangle>\<in>\<Union>F"
    obtain p where p: "p\<in>F" "\<langle>x,0\<rangle>\<in>p" using t by blast
    obtain q where q: "q\<in>F" "\<langle>x,1\<rangle>\<in>q" using v by blast
    obtain z where z: "z\<in>F" "p\<subseteq>z" "q\<subseteq>z" using bspec[OF bspec[OF a(3) p(1)] q(1)] by blast
    show False using conjunct2[OF g[OF z(1)]] subsetD[OF z(2) p(2)] subsetD[OF z(3) q(2)]
      unfolding consistent_bits_def by blast
  qed
  have u: "ancestors(T,seen(r,\<Union>F),J)"
  proof (unfold ancestors_def, intro ballI impI)
    fix x y assume x: "x\<in>T" and y: "y\<in>seen(r,\<Union>F)" and h: "J(x,y)"
    obtain p where p: "p\<in>F" "y\<in>seen(r,p)" using union_nodes[OF a(2) y] by blast
    have "x\<in>seen(r,p)" using record_closed[OF subsetD[OF a(1) p(1)]] x p(2) h
      unfolding ancestors_def by blast
    then show "x\<in>seen(r,\<Union>F)" using p(1) unfolding seen_def by blast
  qed
  show ?thesis using b c u by simp
qed

theorem filter_splits:
  assumes t: "rooted(T,r,d,J)" and f: "directed_in(records(T,r,d,J),F)" and h: "meets_heights(F,r,d)"
  shows "splitting(T,r,\<Union>F,J)"
proof -
  have a: "F\<subseteq>records(T,r,d,J)" "F\<noteq>0" "\<forall>p\<in>F. \<forall>q\<in>F. \<exists>u\<in>F. p\<subseteq>u \<and> q\<subseteq>u"
    using f unfolding directed_in_def by auto
  have rr: "r\<in>T" using t unfolding rooted_def by blast
  have v: "\<forall>x\<in>seen(r,\<Union>F). fork_at(\<Union>F,x,J)"
  proof (rule ballI)
    fix x assume x: "x\<in>seen(r,\<Union>F)"
    obtain p where p: "p\<in>F" "x\<in>seen(r,p)" using union_nodes[OF a(2) x] by blast
    have xx: "x\<in>T" by (rule subsetD[OF FinD[OF seen_fin[OF rr record_palette[OF subsetD[OF a(1) p(1)]]]] p(2)])
    have nn: "d(x)\<in>nat" using t xx unfolding rooted_def by blast
    have n: "succ(d(x))\<in>nat" using nn by simp
    obtain q where q: "q\<in>F" "tall(r,q,succ(d(x)),d)" using bspec[OF h[unfolded meets_heights_def] n] by blast
    obtain u where u: "u\<in>F" "p\<subseteq>u" "q\<subseteq>u" using bspec[OF bspec[OF a(3) p(1)] q(1)] by blast
    have m: "x\<in>seen(r,u)" by (rule subsetD[OF seen_mono[OF u(2)] p(2)])
    have w: "fork_at(u,x,J)" by (rule higher_forks[OF subsetD[OF a(1) u(1)] height_open[OF q(2) u(3)] m])
    have "u\<subseteq>\<Union>F" using u(1) by blast
    then show "fork_at(\<Union>F,x,J)" by (rule fork_mono[OF _ w])
  qed
  show ?thesis using union_palette[OF f] v unfolding splitting_def by simp
qed

end
