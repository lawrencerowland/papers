theory Consensus
 imports Least_Radius
begin

section \<open>A representative independent of an origin and of a choice of centre\<close>

definition optimal :: "[i,i,i,i]\<Rightarrow>i" where
 "optimal(I,D,u,S) \<equiv> centres(I,D,u,S,\<mu> n. n\<in>nat \<and> centres(I,D,u,S,n)\<noteq>0)"

definition unanimous :: "[i,i,i]\<Rightarrow>i" where
 "unanimous(D,M,j) \<equiv> {d\<in>D. \<forall>w\<in>M. w`j=d}"

definition agree_or :: "[i,i,i,i]\<Rightarrow>i" where
 "agree_or(D,M,j,z) \<equiv> if unanimous(D,M,j)=0 then z else \<Union>(unanimous(D,M,j))"

definition consensus :: "[i,i,i,i]\<Rightarrow>i" where
 "consensus(I,D,M,z) \<equiv> (\<lambda>j\<in>I. agree_or(D,M,j,z))"

lemma self_chart:
 assumes u: "u\<in>I -> D"
 shows "u\<in>chart(I,D,u)"
 using u unfolding chart_def mismatch_def by simp

lemma in_chart_again:
 assumes x: "x\<in>chart(I,D,u)" and y: "y\<in>chart(I,D,u)"
 shows "y\<in>chart(I,D,x)"
proof -
  have t: "y\<in>I -> D" using y unfolding chart_def by blast
  show ?thesis using t mismatch_finite[OF x y] unfolding chart_def by blast
qed

lemma same_chart:
 assumes u: "u\<in>I -> D" and v: "v\<in>chart(I,D,u)"
 shows "chart(I,D,u)=chart(I,D,v)"
proof -
  have uv: "u\<in>chart(I,D,v)" by (rule in_chart_again[OF v self_chart[OF u]])
  show ?thesis by (rule equalityI, rule subsetI, rule in_chart_again[OF v], assumption,
    rule subsetI, rule in_chart_again[OF uv], assumption)
qed

lemma same_optimal:
 assumes same: "chart(I,D,u)=chart(I,D,v)"
 shows "optimal(I,D,u,S)=optimal(I,D,v,S)"
 unfolding optimal_def centres_def by (simp only: same)

lemma optimal_bound:
 assumes s: "S\<subseteq>chart(I,D,u)" and a: "a\<in>S" and k: "k\<in>nat"
  and d: "\<And>x y. \<lbrakk>x\<in>S; y\<in>S\<rbrakk> \<Longrightarrow> mismatch(I,x,y) \<lesssim> k"
 shows "optimal(I,D,u,S)\<noteq>0 \<and> Finite({j\<in>I. \<exists>w\<in>optimal(I,D,u,S). w`j\<noteq>a`j})"
proof -
  obtain r where rn: "r\<in>nat" and ok: "centres(I,D,u,S,r)\<noteq>0"
    and lower: "\<forall>n\<in>r. centres(I,D,u,S,n)=0"
    and small: "\<forall>t\<in>S. Finite({j\<in>I. \<exists>w\<in>centres(I,D,u,S,r). w`j\<noteq>t`j})"
   using bounded_words[OF s a k d] by blast
  have least: "(\<mu> n. n\<in>nat \<and> centres(I,D,u,S,n)\<noteq>0)=r"
  proof (rule Least_equality)
    show "r\<in>nat \<and> centres(I,D,u,S,r)\<noteq>0" using rn ok by blast
  next
    show "Ord(r)" by (rule nat_into_Ord[OF rn])
  next
    fix n assume lt: "n<r"
    show "\<not>(n\<in>nat \<and> centres(I,D,u,S,n)\<noteq>0)" using lower ltD[OF lt] by blast
  qed
  show ?thesis unfolding optimal_def by (simp only: least, rule conjI[OF ok bspec[OF small a]])
qed

lemma one_letter:
 assumes m: "M\<noteq>0" and v: "v\<in>unanimous(D,M,j)"
 shows "unanimous(D,M,j)={v}"
proof -
  obtain w where w: "w\<in>M" using m by blast
  have wd: "w`j=v" using v w unfolding unanimous_def by blast
  have all: "\<And>a. a\<in>unanimous(D,M,j) \<Longrightarrow> w`j=a"
    using w unfolding unanimous_def by blast
  show ?thesis
  proof (rule equalityI)
    show "unanimous(D,M,j)\<subseteq>{v}"
    proof (rule subsetI)
      fix a assume a: "a\<in>unanimous(D,M,j)"
      have "a=v" by (rule trans[OF sym[OF all[OF a]] wd])
      thus "a\<in>{v}" by simp
    qed
    show "{v}\<subseteq>unanimous(D,M,j)" using v by blast
  qed
qed

lemma agree_typed:
 assumes m: "M\<noteq>0" and z: "z\<in>D"
 shows "agree_or(D,M,j,z)\<in>D"
proof (cases "unanimous(D,M,j)=0")
  case True thus ?thesis using z unfolding agree_or_def by simp
next
  case False
  then obtain v where v: "v\<in>unanimous(D,M,j)" by blast
  have "v\<in>D" using v unfolding unanimous_def by blast
  thus ?thesis unfolding agree_or_def by (simp add: one_letter[OF m v])
qed

lemma agree_fixed:
 assumes m: "M\<noteq>0" and v: "v\<in>D" and a: "\<And>w. w\<in>M \<Longrightarrow> w`j=v"
 shows "agree_or(D,M,j,z)=v"
proof -
  have hit: "v\<in>unanimous(D,M,j)" using v a unfolding unanimous_def by blast
  show ?thesis unfolding agree_or_def by (simp add: one_letter[OF m hit])
qed

theorem consensus_in_class:
 assumes s: "S\<subseteq>chart(I,D,u)" and a: "a\<in>S" and k: "k\<in>nat" and z: "z\<in>D"
    and d: "\<And>x y. \<lbrakk>x\<in>S; y\<in>S\<rbrakk> \<Longrightarrow> mismatch(I,x,y) \<lesssim> k"
    and u: "u\<in>I -> D"
 shows "consensus(I,D,optimal(I,D,u,S),z)\<in>chart(I,D,u)"
proof -
  let ?M = "optimal(I,D,u,S)"
  let ?c = "consensus(I,D,?M,z)"
  have ne: "?M\<noteq>0" and fin: "Finite({j\<in>I. \<exists>w\<in>?M. w`j\<noteq>a`j})"
    using optimal_bound[OF s a k d] by blast+
  have at: "a\<in>chart(I,D,u)" by (rule subsetD[OF s a])
  have ta: "a\<in>I -> D" using at unfolding chart_def by blast
  have tc: "?c\<in>I -> D" unfolding consensus_def by (rule lam_type, rule agree_typed[OF ne z])
  have sub: "mismatch(I,a,?c)\<subseteq>{j\<in>I. \<exists>w\<in>?M. w`j\<noteq>a`j}"
  proof (rule subsetI)
    fix j assume ji: "j\<in>mismatch(I,a,?c)"
    have j: "j\<in>I" and ch: "a`j\<noteq>?c`j" using ji unfolding mismatch_def by blast+
    show "j\<in>{j\<in>I. \<exists>w\<in>?M. w`j\<noteq>a`j}"
    proof (rule CollectI, rule j, rule ccontr)
      assume no: "\<not>(\<exists>w\<in>?M. w`j\<noteq>a`j)"
      have all: "\<And>w. w\<in>?M \<Longrightarrow> w`j=a`j" using no by blast
      have res: "agree_or(D,?M,j,z)=a`j" by (rule agree_fixed[OF ne apply_type[OF ta j] all])
      have "?c`j=a`j" unfolding consensus_def by (simp add: j res)
      thus False using ch by simp
    qed
  qed
  have "?c\<in>chart(I,D,a)" unfolding chart_def by (rule CollectI, rule tc, rule subset_Finite[OF sub fin])
  thus ?thesis by (simp only: same_chart[OF u at])
qed

end
