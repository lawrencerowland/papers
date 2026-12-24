section \<open>One orbit of supports\<close>
theory Moved_Samples imports Count_New_Stages
begin

text \<open>S indexes the supports of one shape over the base. L is the
  chosen initial set of indices and u is the next index. D(v,w)
  says that the copies v,w are disjoint off the base. Transport
  is used twice, first for fixed L and then for a relocated L.\<close>

definition pool :: "[i,i\<Rightarrow>i]\<Rightarrow>i" where
  "pool(S,A) \<equiv> \<Union>v\<in>S. A(v)"

definition avoids_base :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "avoids_base(v,L,D) \<equiv> \<forall>w\<in>L. D(v,w)"

lemma union_replies:
  assumes a: "\<And>v. v\<in>S \<Longrightarrow> answered_by(P,A(v),B,M)"
  shows "answered_by(P,pool(S,A),B,M)"
proof (unfold answered_by_def, intro ballI impI)
  fix p assume p: "p\<in>P" and h: "touches(p,pool(S,A),M)"
  obtain v where v: "v\<in>S" "touches(p,A(v),M)" using h unfolding touches_def pool_def by blast
  show "touches(p,B,M)" by (rule mp[OF bspec[OF a[OF v(1), unfolded answered_by_def] p] v(2)])
qed

lemma pool_in_pool:
  assumes a: "L\<subseteq>S"
  shows "pool(L,A)\<subseteq>pool(S,A)"
  using a unfolding pool_def by blast

lemma move_replies:
  assumes a: "answered_by(P,A(u),pool(L,A),M)"
    and tr: "\<And>f. f\<in>G \<Longrightarrow> answered_by(P,A(u),pool(L,A),M)
          \<Longrightarrow> answered_by(P,A(f`u),pool(f `` L,A),M)"
    and fixed:  "\<And>v. \<lbrakk>v\<in>S; avoids_base(v,L,D)\<rbrakk> \<Longrightarrow> \<exists>f\<in>G. f`u=v \<and> f `` L=L"
    and move: "\<And>v. v\<in>S \<Longrightarrow> \<exists>f\<in>G. f`u=v \<and> (\<forall>w\<in>f `` L. w\<in>S \<and> avoids_base(w,L,D))"
  shows "answered_by(P,pool(S,A),pool(L,A),M)"
proof -
  have fresh: "\<And>v. \<lbrakk>v\<in>S; avoids_base(v,L,D)\<rbrakk> \<Longrightarrow> answered_by(P,A(v),pool(L,A),M)"
  proof -
    fix v assume v: "v\<in>S" "avoids_base(v,L,D)"
    obtain f where f: "f\<in>G" "f`u=v" "f `` L=L" using fixed[OF v] by blast
    show "answered_by(P,A(v),pool(L,A),M)" using tr[OF f(1) a] by (simp only: f(2,3))
  qed
  show ?thesis
  proof (rule union_replies)
    fix v assume v: "v\<in>S"
    obtain f where f: "f\<in>G" "f`u=v" "\<forall>w\<in>f `` L. w\<in>S \<and> avoids_base(w,L,D)" using move[OF v] by (blast 6)
    have r: "answered_by(P,A(v),pool(f `` L,A),M)" using tr[OF f(1) a] by (simp only: f(2))
    have g: "answered_by(P,pool(f `` L,A),pool(L,A),M)"
    proof (rule union_replies)
      fix w assume w: "w\<in>f `` L"
      note b = bspec[OF f(3) w]
      show "answered_by(P,A(w),pool(L,A),M)" by (rule fresh[OF conjunct1[OF b] conjunct2[OF b]])
    qed
    show "answered_by(P,A(v),pool(L,A),M)" by (rule preserve_again[OF r g])
  qed
qed

end
