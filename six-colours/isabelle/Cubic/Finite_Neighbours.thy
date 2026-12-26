theory Finite_Neighbours
  imports Lock_Choice
begin

section \<open>A matching with finite choices at each point\<close>

context finite_options
begin

definition left_after where
  "left_after M a = {b\<in>f a. (a,b)\<notin>M}"

definition deletions where
  "deletions = {M. satisfies_hall A (left_after M)}"

lemma initial: "{}\<in>deletions"
  using hall by (simp add: deletions_def left_after_def[abs_def])

lemma remaining_finite: "x\<in>A \<Longrightarrow> finite (left_after M x)"
  by (simp add: left_after_def finite_each)

lemma chain_ok:
  assumes chain: "subset.chain deletions C" and ne: "C\<noteq>{}"
  shows "\<Union>C \<in> deletions"
  unfolding deletions_def mem_Collect_eq satisfies_hall_def
proof (intro allI impI)
  fix U
  assume a: "U\<subseteq>A" and fin: "finite U"
  let ?p = "(U \<times> options_for f U) \<inter> \<Union>C"
  have f: "finite ?p" using fin range_finite[OF fin a] by simp
  obtain M where m: "M\<in>C" "?p\<subseteq>M"
    by (rule finite_subset_Union_chain[OF f Int_lower2 ne chain]) (rule that, assumption+)
  have h: "satisfies_hall A (left_after M)"
    using chain m(1) unfolding subset_chain_def deletions_def by blast
  have v: "left_after M u = left_after (\<Union>C) u" if u: "u\<in>U" for u
  proof (rule set_eqI, rule iffI)
    fix y
    assume y: "y\<in>left_after M u"
    then have "y\<in>f u" "(u,y)\<notin>M" unfolding left_after_def by auto
    then have "(u,y)\<in>U \<times> options_for f U" using u by (auto simp: options_iff)
    then show "y\<in>left_after (\<Union>C) u" using y m(2) unfolding left_after_def by blast
  next
    fix y
    show "y\<in>left_after (\<Union>C) u \<Longrightarrow> y\<in>left_after M u"
      using m(1) unfolding left_after_def by blast
  qed
  have "options_for (left_after M) U = options_for (left_after (\<Union>C)) U"
    by (unfold options_for_def, rule arg_cong[where f=Union], rule image_cong[OF refl], rule v, assumption)
  then show "card U \<le> card (options_for (left_after (\<Union>C)) U)"
    using h[unfolded satisfies_hall_def, THEN spec, THEN mp, OF a, THEN mp, OF fin] by simp
qed

lemma maximal_deletion:
  obtains M where "satisfies_hall A (left_after M)"
    "\<And>N. satisfies_hall A (left_after N) \<Longrightarrow> M\<subseteq>N \<Longrightarrow> M=N"
proof -
  have ne: "deletions\<noteq>{}" using initial by auto
  have all: "\<And>C. C\<noteq>{} \<Longrightarrow> subset.chain deletions C \<Longrightarrow> \<Union>C\<in>deletions"
    by (rule chain_ok, assumption+)
  from subset_Zorn_nonempty[OF ne all]
  obtain M where u: "M\<in>deletions" "\<forall>N\<in>deletions. M\<subseteq>N \<longrightarrow> N=M"
    by blast
  show thesis by (rule that[of M]) (use u in \<open>auto simp: deletions_def\<close>)
qed

lemma full_matching:
  obtains g where "inj_on g A" "\<And>x. x\<in>A \<Longrightarrow> g x\<in>f x"
proof -
  obtain M where h: "satisfies_hall A (left_after M)"
      and max: "\<And>N. satisfies_hall A (left_after N) \<Longrightarrow> M\<subseteq>N \<Longrightarrow> M=N"
    by (rule maximal_deletion) (rule that, assumption+)
  interpret R: finite_options A "left_after M"
    by (rule finite_options.intro[OF remaining_finite h])
  have uniq: "\<exists>b. left_after M a = {b}" if a: "a\<in>A" for a
  proof -
    obtain b where b: "b\<in>left_after M a" and keep: "satisfies_hall A ((left_after M)(a:={b}))"
      by (rule R.lock_one[OF a]) (rule that, assumption+)
    let ?N = "M \<union> ({a} \<times> (left_after M a - {b}))"
    have eq: "left_after ?N = (left_after M)(a:={b})"
      by (rule ext, rule set_eqI) (use b in \<open>auto simp: left_after_def split: if_splits\<close>)
    have same: "M= ?N" by (rule max, simp only: eq keep, simp)
    have "left_after M a = {b}" using fun_cong[OF eq, of a] by (simp only: same[symmetric] fun_upd_same)
    then show ?thesis by auto
  qed
  obtain g where g: "\<And>a. a\<in>A \<Longrightarrow> left_after M a={g a}"
    using bchoice[of A "\<lambda>a b. left_after M a={b}", OF _] uniq by blast
  have inj: "inj_on g A"
  proof (rule inj_onI, rule ccontr)
    fix x y
    assume x: "x\<in>A" and y: "y\<in>A" and e: "g x=g y" and ne: "x\<noteq>y"
    have "card {x,y} \<le> card (options_for (left_after M) {x,y})" by (rule R.bound) (simp_all add: x y)
    then show False by (simp add: g[OF x] g[OF y] e ne)
  qed
  show thesis by (rule that[OF inj]) (use g in \<open>simp add: left_after_def, blast\<close>)
qed

end

end
