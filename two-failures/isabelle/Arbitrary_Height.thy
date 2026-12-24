section \<open>Completing any prescribed finite height\<close>
theory Arbitrary_Height imports Filling_A_Level
begin

lemma fill_before:
  assumes t: "rooted(T,r,d,J)" and s: "colour_supply(T,r,W,J)"
    and p: "p\<in>palettes(T,r)" and a: "ancestors(T,seen(r,p),J)"
    and u: "p\<subseteq>W" and n: "n\<in>nat"
  shows "\<exists>q. ready(T,r,q,n,d,J) \<and> p\<subseteq>q \<and> q\<subseteq>W \<and>
    (\<forall>v\<in>seen(r,q). v\<in>seen(r,p) \<or> d(v)\<subseteq>n)"
using n
proof (induct n)
  case 0 show ?case by (rule exI[where x=p], use p a u in \<open>auto simp: ready_def\<close>)
next
  case (succ n)
  obtain q where q: "ready(T,r,q,n,d,J)" "p\<subseteq>q" "q\<subseteq>W"
    "\<forall>v\<in>seen(r,q). v\<in>seen(r,p) \<or> d(v)\<subseteq>n" using succ.hyps(2) by blast
  obtain z where z: "ready(T,r,z,succ(n),d,J)" "q\<subseteq>z" "z\<subseteq>W"
      "\<forall>v\<in>seen(r,z). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,q)" using fill_level[OF t s q(1,3)] by blast
  have h: "\<forall>v\<in>seen(r,z). v\<in>seen(r,p) \<or> d(v)\<subseteq>succ(n)"
  proof (rule ballI)
    fix v assume v: "v\<in>seen(r,z)"
    show "v\<in>seen(r,p) \<or> d(v)\<subseteq>succ(n)"
    proof (cases "d(v)=succ(n)")
      case True then show ?thesis by simp
    next
      case False
      have w: "v\<in>seen(r,q)" by (rule mp[OF bspec[OF z(4) v] False])
      show ?thesis using bspec[OF q(4) w] by blast
    qed
  qed
  show ?case by (rule exI[where x=z], use z(1,3) subset_trans[OF q(2) z(2)] h in auto)
qed


lemma reaches_height:
  assumes t: "rooted(T,r,d,J)" and n: "n\<in>nat" and h: "ready(T,r,p,n,d,J)"
  shows "\<exists>x\<in>seen(r,p). d(x)=n"
using n h
proof (induct n)
  case 0
  have b: "d(r)=0" using t unfolding rooted_def by blast
  show ?case by (rule bexI[where x=r], simp_all add: seen_def b)
next
  case (succ n)
  have a: "p\<in>palettes(T,r)" "ancestors(T,seen(r,p),J)"
    "\<forall>x\<in>seen(r,p). d(x)\<in>succ(n) \<longrightarrow> fork_at(p,x,J)" using succ.prems unfolding ready_def by auto
  have z: "ready(T,r,p,n,d,J)" using a unfolding ready_def by blast
  obtain x where x: "x\<in>seen(r,p)" "d(x)=n" using succ.hyps(2)[OF z] by blast
  have r: "r\<in>T" using t unfolding rooted_def by blast
  have v: "x\<in>T" by (rule subsetD[OF FinD[OF seen_fin[OF r a(1)]] x(1)])
  have u: "fork_at(p,x,J)" using bspec[OF a(3) x(1)] x(2) by simp
  obtain y where y: "J(x,y)" "\<langle>y,0\<rangle>\<in>p" using u unfolding fork_at_def by blast
  have e: "d(y)=succ(n)" using branch_data[OF t v y(1)] x(2) by simp
  show ?case by (rule bexI[where x=y], rule e, use y(2) in \<open>unfold seen_def, blast\<close>)
qed

lemma finish_colouring:
  assumes t: "rooted(T,r,d,J)" and s: "colour_supply(T,r,W,J)" and n: "n\<in>nat"
    and p: "p\<in>palettes(T,r)" and a: "ancestors(T,seen(r,p),J)" and u: "p\<subseteq>W"
  shows "\<exists>q\<in>records(T,r,d,J). p\<subseteq>q \<and> q\<subseteq>W \<and> tall(r,q,n,d)"
proof -
  have rr: "r\<in>T" using t unfolding rooted_def by blast
  obtain k where k: "k\<in>nat" "n\<subseteq>k" "\<forall>x\<in>seen(r,p). d(x)\<subseteq>k"
    using finite_height[OF t n seen_fin[OF rr p]] by blast
  obtain q where q: "ready(T,r,q,k,d,J)" "p\<subseteq>q" "q\<subseteq>W" "\<forall>x\<in>seen(r,q). x\<in>seen(r,p) \<or> d(x)\<subseteq>k"
    using fill_before[OF t s p a u k(1)] by blast
  have z: "q\<in>palettes(T,r)" using q(1) unfolding ready_def by simp
  have v: "\<forall>x\<in>seen(r,q). d(x)\<subseteq>k" using q(4) k(3) by blast
  have b: "q\<in>records(T,r,d,J)" by (unfold records_def, rule CollectI[OF z],
    rule bexI[OF _ k(1)], rule conjI[OF q(1) v])
  obtain x where x: "x\<in>seen(r,q)" "d(x)=k" using reaches_height[OF t k(1) q(1)] by blast
  have m: "tall(r,q,n,d)" unfolding tall_def by (rule bexI[OF _ x(1)], simp add: x(2) k(2))
  show ?thesis by (rule bexI[OF _ b], use q(2,3) m in simp)
qed

end
