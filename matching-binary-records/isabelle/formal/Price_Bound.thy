theory Price_Bound
  imports Bounded_Levels
begin

section \<open>The lower bound from a system of finite levels\<close>

locale priced_tree =
  fixes d :: "'v \<Rightarrow> 'v \<Rightarrow> real"
    and pr :: "nat \<Rightarrow> 'v \<Rightarrow> 'w"
    and T :: "nat \<Rightarrow> 't set"
    and p :: "nat \<Rightarrow> 't \<Rightarrow> 't"
    and l r :: "nat \<Rightarrow> 't \<Rightarrow> 'w"
    and w :: "nat \<Rightarrow> 't \<Rightarrow> real"
  assumes pos: "\<And>u v. 0 \<le> d u v"
      and diag: "\<And>u. d u u = 0"
      and symmetry: "\<And>u v. d u v = d v u"
      and triangle: "\<And>u v z. d u z \<le> d u v + d v z"
      and sep: "\<And>x y. x \<noteq> y \<Longrightarrow> eventually (\<lambda>n. pr n x \<noteq> pr n y) sequentially"
      and branch: "\<And>N b. follows T p N b \<Longrightarrow>
         \<exists>a c q. (\<forall>k. l (N+k) (b k) = pr (N+k) a \<and> r (N+k) (b k) = pr (N+k) c)
              \<and> ((\<lambda>k. w (N+k) (b k)) \<longlongrightarrow> q) sequentially \<and> d a c \<le> q"
begin

lemma array_bound:
  fixes S :: "nat \<Rightarrow> 't set"
  assumes mem: "\<And>n. S n \<subseteq> T n" and fin: "\<And>n. finite (S n)"
      and cap: "\<And>n. card (S n) \<le> B"
      and cover: "\<And>n. S n \<subseteq> p n ` S (Suc n)"
      and endpoint: "\<And>n. ends_at (S n) (l n) (r n) (pr n x) (pr n y)"
      and price: "\<And>n. (\<Sum>t\<in>S n. w n t) \<le> M"
  shows "d x y \<le> M"
proof -
  obtain N h where bij: "\<And>k. bij_betw (h k) (S N) (S (N+k))"
    and walk: "\<And>i. i \<in> S N \<Longrightarrow> follows S p N (\<lambda>k. h k i)"
    by (rule finite_threads[where S=S and p=p and B=B, OF fin cap cover]) (assumption | rule that)+
  have tree: "follows T p N (\<lambda>k. h k i)" if i: "i \<in> S N" for i
    proof -
    have both: "\<And>k. h k i \<in> S (N+k) \<and> p (N+k) (h (Suc k) i) = h k i"
      using walk[OF i] unfolding follows_def by (rule spec)
    show ?thesis unfolding follows_def
      by (intro allI conjI) (use both mem in fastforce)+
  qed
  let ?I = "S N"
  let ?Ok = "\<lambda>i a c q.
      (\<forall>k. l (N+k) (h k i) = pr (N+k) a \<and> r (N+k) (h k i) = pr (N+k) c)
          \<and> ((\<lambda>k. w (N+k) (h k i)) \<longlongrightarrow> q) sequentially \<and> d a c \<le> q"
  have repr: "\<forall>i\<in>?I. \<exists>a c q. ?Ok i a c q"
    by (intro ballI) (rule branch[OF tree])
  obtain a where ha: "\<forall>i\<in>?I. \<exists>c q. ?Ok i (a i) c q"
    using bchoice[OF repr] by (elim exE) assumption
  obtain c where hc: "\<forall>i\<in>?I. \<exists>q. ?Ok i (a i) (c i) q"
    using bchoice[OF ha] by (elim exE) assumption
  obtain q where hq: "\<forall>i\<in>?I. ?Ok i (a i) (c i) (q i)"
    using bchoice[OF hc] by (elim exE) assumption
  have faces: "l (N+k) (h k i) = pr (N+k) (a i)"
              "r (N+k) (h k i) = pr (N+k) (c i)"
    if "i \<in> ?I" for i k using hq that by auto
  have limit: "((\<lambda>k. w (N+k) (h k i)) \<longlongrightarrow> q i) sequentially" if "i \<in> ?I" for i
    using hq that by auto
  have paid: "d (a i) (c i) \<le> q i" if "i \<in> ?I" for i
    using hq that by auto
  let ?V = "insert x (insert y (a ` ?I \<union> c ` ?I))"
  have fv: "finite ?V" by (simp add: fin)
  have separating: "\<exists>k. inj_on (pr (N+k)) ?V"
    by (rule finite_separation) (rule sep, assumption, rule fv)
  then obtain k where inject: "inj_on (pr (N+k)) ?V" by (elim exE) assumption
  have actual: "ends_at ?I a c x y"
  proof (rule ends_unlabel[OF inject])
    show "ends_at ?I (pr (N+k) \<circ> a) (pr (N+k) \<circ> c) (pr (N+k) x) (pr (N+k) y)"
      by (rule ends_reindex[OF bij[of k] _ _ endpoint]) (simp_all add: faces)
  qed
  have cost: "((\<lambda>k. \<Sum>i\<in>?I. w (N+k) (h k i)) \<longlongrightarrow> (\<Sum>i\<in>?I. q i)) sequentially"
    by (rule tendsto_sum[where f="\<lambda>i k. w (N+k) (h k i)"]) (rule limit)
  have ub: "(\<Sum>i\<in>?I. w (N+k) (h k i)) \<le> M" for k
    unfolding sum.reindex_bij_betw[OF bij[of k], of "w (N+k)"] by (rule price)
  have "d x y \<le> (\<Sum>i\<in>?I. d (a i) (c i))"
    by (rule edge_sum_bound[where d=d, OF pos diag symmetry triangle fin actual])
  also have "\<dots> \<le> (\<Sum>i\<in>?I. q i)" by (rule sum_mono) (rule paid)
  also have "\<dots> \<le> M" by (rule tendsto_upperbound[OF cost]) (simp_all add: ub)
  finally show ?thesis .
qed

end
end
