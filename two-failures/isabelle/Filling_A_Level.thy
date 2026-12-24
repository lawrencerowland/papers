section \<open>A complete level can be supplied without countable choice\<close>
theory Filling_A_Level imports Supply
begin

lemma add_fork:
  assumes t: "rooted(T,r,d,J)" and s: "colour_supply(T,r,W,J)"
    and h: "ready(T,r,p,n,d,J)" and u: "p\<subseteq>W"
    and x: "x\<in>seen(r,p)" and l: "d(x)=n"
  shows "\<exists>q. ready(T,r,q,n,d,J) \<and> p\<subseteq>q \<and> q\<subseteq>W \<and> fork_at(q,x,J) \<and>
    (\<forall>v\<in>seen(r,q). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,p))"
proof -
  have a: "p\<in>palettes(T,r)" "ancestors(T,seen(r,p),J)"
       "\<forall>v\<in>seen(r,p). d(v)\<in>n \<longrightarrow> fork_at(p,v,J)" using h unfolding ready_def by auto
  have rr: "r\<in>T" using t unfolding rooted_def by blast
  have xx: "x\<in>T" by (rule subsetD[OF FinD[OF seen_fin[OF rr a(1)]] x])
  obtain y z where y: "J(x,y)" "\<langle>y,0\<rangle>\<in>W" "\<langle>y,1\<rangle>\<notin>p" and z: "J(x,z)" "\<langle>z,1\<rangle>\<in>W" "\<langle>z,0\<rangle>\<notin>p" and e: "y\<noteq>z"
    using bspec[OF mp[OF bspec[OF s[unfolded colour_supply_def] a(1)] u] x] by blast
  let ?q = "cons(\<langle>y,0\<rangle>,cons(\<langle>z,1\<rangle>,p))"
  note yb = branch_data[OF t xx y(1)]
  note zb = branch_data[OF t xx z(1)]
  have f: "?q\<in>Fin(tokens(T,r))" using yb zb conjunct1[OF graphD[OF a(1)]] by (simp add: tokens_def)
  have c: "consistent_bits(?q)"
    using e y(3) z(3) conjunct2[OF conjunct2[OF graphD[OF a(1)]]] by (auto simp: consistent_bits_def)
  have q: "?q\<in>palettes(T,r)" using f c unfolding palettes_def by simp
  have b: "p\<subseteq>?q" "?q\<subseteq>W" using u y(2) z(2) by blast+
  have j: "fork_at(?q,x,J)" using y(1) z(1) unfolding fork_at_def by blast
  have g: "seen(r,?q)=cons(y,cons(z,seen(r,p)))" unfolding seen_def by auto
  have uniq: "\<And>i j. \<lbrakk>i\<in>T; J(i,j); J(x,j)\<rbrakk> \<Longrightarrow> i=x" using t xx unfolding rooted_def by blast
  have anc: "ancestors(T,seen(r,?q),J)"
    using uniq[OF _ _ y(1)] uniq[OF _ _ z(1)] x a(2) by (auto simp: g ancestors_def)
  have small: "\<forall>v\<in>seen(r,?q). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,p)"
    using yb zb l by (auto simp: g)
  have good: "\<forall>v\<in>seen(r,?q). d(v)\<in>n \<longrightarrow> fork_at(?q,v,J)"
      proof (intro ballI impI)
    fix v assume v: "v\<in>seen(r,?q)" "d(v)\<in>n"
    have iv: "d(v)\<in>succ(n)" using v(2) by blast
    have e: "d(v)\<noteq>succ(n)" by (rule mem_imp_not_eq[OF iv])
    have w: "v\<in>seen(r,p)" using bspec[OF small v(1)] e by simp
    show "fork_at(?q,v,J)" by (rule fork_mono[OF b(1) mp[OF bspec[OF a(3) w] v(2)]])
  qed
  show ?thesis by (rule exI[where x="?q"], use q anc good b j small in \<open>simp add: ready_def\<close>)
qed


lemma fill_some:
  assumes t: "rooted(T,r,d,J)" and s: "colour_supply(T,r,W,J)"
    and h: "ready(T,r,p,n,d,J)" and u: "p\<subseteq>W"
    and a: "A\<in>Fin({x\<in>seen(r,p). d(x)=n})"
  shows "\<exists>q. ready(T,r,q,n,d,J) \<and> p\<subseteq>q \<and> q\<subseteq>W \<and> (\<forall>x\<in>A. fork_at(q,x,J)) \<and>
    (\<forall>v\<in>seen(r,q). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,p))"
using a
proof (induct rule: Fin_induct)
  case 0 show ?case by (rule exI[where x=p], use h u in auto)
next
  case (cons x A)
  obtain q where q: "ready(T,r,q,n,d,J)" "p\<subseteq>q" "q\<subseteq>W" "\<forall>x\<in>A. fork_at(q,x,J)"
    "\<forall>v\<in>seen(r,q). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,p)" using cons.hyps(4) by blast
  have b: "x\<in>seen(r,q)" "d(x)=n" using cons.hyps(1) seen_mono[OF q(2), of r] by auto
  obtain z where z: "ready(T,r,z,n,d,J)" "q\<subseteq>z" "z\<subseteq>W" "fork_at(z,x,J)"
    "\<forall>v\<in>seen(r,z). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,q)"
    using add_fork[OF t s q(1) q(3) b] by blast
  have m: "\<forall>v\<in>cons(x,A). fork_at(z,v,J)"
  proof (rule ballI)
    fix v assume v: "v\<in>cons(x,A)"
    show "fork_at(z,v,J)"
    proof (cases "v=x")
      case True then show ?thesis using z(4) by simp
    next
      case False
      have "v\<in>A" using v False by simp
      then show ?thesis by (rule fork_mono[OF z(2) bspec[OF q(4)]])
    qed
  qed
  have l: "\<forall>v\<in>seen(r,z). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,p)" using q(5) z(5) by blast
  show ?case by (rule exI[where x=z], use z(1,3) subset_trans[OF q(2) z(2)] l m in auto)
qed

lemma fill_level:
  assumes t: "rooted(T,r,d,J)" and s: "colour_supply(T,r,W,J)"
    and h: "ready(T,r,p,n,d,J)" and u: "p\<subseteq>W"
  shows "\<exists>q. ready(T,r,q,succ(n),d,J) \<and> p\<subseteq>q \<and> q\<subseteq>W \<and>
    (\<forall>v\<in>seen(r,q). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,p))"
proof -
  have rr: "r\<in>T" using t unfolding rooted_def by blast
  have g: "p\<in>palettes(T,r)" using h unfolding ready_def by blast
  let ?A = "{x\<in>seen(r,p). d(x)=n}"
  have f: "Finite(?A)" by (rule subset_Finite[OF Collect_subset Fin_into_Finite[OF seen_fin[OF rr g]]])
  obtain q where q: "ready(T,r,q,n,d,J)" "p\<subseteq>q" "q\<subseteq>W" "\<forall>x\<in>?A. fork_at(q,x,J)"
    "\<forall>v\<in>seen(r,q). d(v)\<noteq>succ(n) \<longrightarrow> v\<in>seen(r,p)"
    using fill_some[OF t s h u Finite_into_Fin[OF f]] by blast
  have v: "\<forall>x\<in>seen(r,q). d(x)\<in>succ(n) \<longrightarrow> fork_at(q,x,J)"
  proof (intro ballI impI)
    fix x assume x: "x\<in>seen(r,q)" "d(x)\<in>succ(n)"
    have k: "d(x)\<noteq>succ(n)" by (rule mem_imp_not_eq[OF x(2)])
    have z: "x\<in>seen(r,p)" using bspec[OF q(5) x(1)] k by simp
    show "fork_at(q,x,J)" using q(1,4) x z unfolding ready_def by blast
  qed
  show ?thesis by (rule exI[where x=q], use q(1,2,3,5) v in \<open>unfold ready_def, blast\<close>)
qed

end
