theory Finite_Centres
  imports Hamming_Step
begin

section \<open>All optimal centres vary on a single finite set of coordinates\<close>

definition active :: "[i,i,i,i]\<Rightarrow>i" where
  "active(I,M,z,k) \<equiv> {j\<in>I. \<exists>w\<in>M. mismatch(I,z,w) \<lesssim> k \<and> j\<in>mismatch(I,z,w)}"

locale hamming =
  fixes I D h S r :: i
  assumes inside: "S\<subseteq>chart(I,D,h)" and radius: "r\<in>nat"
    and tight: "\<And>z. z\<in>chart(I,D,h) \<Longrightarrow> \<exists>x\<in>S. r \<lesssim> mismatch(I,z,x)"
begin

abbreviation best where "best \<equiv> centres(I,D,h,S,r)"

lemma active_bound:
  assumes k: "k\<in>nat" and z: "z\<in>chart(I,D,h)"
  shows "Finite(active(I,best,z,k))"
  using k z
proof (induct k arbitrary: z rule: nat_induct)
  case 0
  have "active(I,best,z,0)=0"
    unfolding active_def by (auto simp add: lepoll_0_iff)
  thus ?case by simp
next
  case (succ n)
  note zt = succ.prems
  obtain x where xs: "x\<in>S" and high: "r \<lesssim> mismatch(I,z,x)" using tight[OF zt] by blast
  have xt: "x\<in>chart(I,D,h)" by (rule subsetD[OF inside xs])
  let ?J = "mismatch(I,z,x)"
  let ?child = "\<lambda>j. active(I,best,z(j:=x`j),n)"
  have jf: "Finite(?J)" by (rule mismatch_finite[OF zt xt])
  have smaller: "\<And>j. j\<in>?J \<Longrightarrow> Finite(?child(j))"
  proof -
    fix j assume j: "j\<in>?J"
    have ji: "j\<in>I" using j unfolding mismatch_def by blast
    show "Finite(?child(j))" by (rule succ.hyps(2)[OF patch_word[OF zt xt ji]])
  qed
  have fin: "Finite(?J \<union> (\<Union>j\<in>?J. ?child(j)))"
    by (rule Finite_Un[OF jf], rule finite_many_parts[OF jf], rule smaller, assumption)
  show ?case
  proof (rule subset_Finite[OF _ fin], rule subsetI)
    fix b assume b: "b\<in>active(I,best,z,succ(n))"
    obtain w where w: "w\<in>best" and dist: "mismatch(I,z,w) \<lesssim> succ(n)" and bw: "b\<in>mismatch(I,z,w)"
      using b unfolding active_def by (blast 7)
    have bi: "b\<in>I" using bw unfolding mismatch_def by blast
    have cap: "mismatch(I,w,x) \<lesssim> r" using w xs unfolding centres_def covers_def by (blast 7)
    show "b\<in>?J \<union> (\<Union>j\<in>?J. ?child(j))"
    proof (cases "b\<in>?J")
      case True
      thus ?thesis by blast
    next
      case False
      obtain j where j: "j\<in>?J" and hit: "w`j=x`j"
        using outside_needs_hit[OF radius cap high bw False] by blast
      have ji: "j\<in>I" and different: "z`j\<noteq>x`j" using j unfolding mismatch_def by blast+
      have dec: "mismatch(I,z(j:=x`j),w) \<lesssim> n" by (rule step_distance[OF different hit ji dist])
      have neq: "b\<noteq>j" using False j by blast
      have still: "b\<in>mismatch(I,z(j:=x`j),w)" using bw neq unfolding mismatch_def by auto
      have bj: "b\<in>?child(j)" unfolding active_def
        by (rule CollectI, rule bi, rule bexI[where x=w], rule conjI[OF dec still], rule w)
      show ?thesis by (rule UnI2, rule UN_I[OF j], rule bj)
    qed
  qed
qed

theorem all_centres_finite:
  assumes a: "a\<in>S"
  shows "Finite({j\<in>I. \<exists>w\<in>best. w`j\<noteq>a`j})"
proof -
  have fin: "Finite(active(I,best,a,r))" by (rule active_bound[OF radius subsetD[OF inside a]])
  show ?thesis
  proof (rule subset_Finite[OF _ fin], rule subsetI)
    fix j assume j: "j\<in>{j\<in>I. \<exists>w\<in>best. w`j\<noteq>a`j}"
    then obtain w where w: "w\<in>best" and d: "w`j\<noteq>a`j" and ji: "j\<in>I" by blast
    have dv: "mismatch(I,w,a) \<lesssim> r" using w a unfolding centres_def covers_def by (blast 7)
    have da: "mismatch(I,a,w) \<lesssim> r" by (subst mismatch_swap, rule dv)
    have ja: "j\<in>mismatch(I,a,w)" using d ji unfolding mismatch_def by auto
    show "j\<in>active(I,best,a,r)" unfolding active_def
      by (rule CollectI, rule ji, rule bexI[where x=w], rule conjI[OF da ja], rule w)
  qed
qed

end
end
