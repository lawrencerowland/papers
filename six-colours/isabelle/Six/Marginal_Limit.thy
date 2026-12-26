theory Marginal_Limit
  imports Six_Base
begin

section \<open>One limiting filter for all the marginals\<close>

lemma marginal_filter:
  obtains U :: "nat filter" where "U \<noteq> bot" "U \<le> sequentially"
    "\<And>P. eventually P U \<or> eventually (\<lambda>n. \<not> P n) U"
proof -
  let ?B = "{F. F \<noteq> bot \<and> F \<le> sequentially}"
  have "\<exists>U\<in>?B. \<forall>F\<in>?B. F \<le> U \<longrightarrow> F = U"
  proof (rule predicate_Zorn[where P="\<lambda>U F. F \<le> U"])
    show "partial_order_on ?B (relation_of (\<lambda>U F. F \<le> U) ?B)"
      by (auto simp: relation_of_def partial_order_on_def preorder_on_def
          refl_on_def trans_def antisym_def intro: order_trans)
    fix C assume c: "C \<in> Chains (relation_of (\<lambda>U F. F \<le> U) ?B)"
    show "\<exists>F\<in>?B. \<forall>G\<in>C. F \<le> G"
    proof (cases "C = {}")
      case True then show ?thesis by (rule_tac x=sequentially in bexI) simp_all
    next
      case False
      have sub: "C \<subseteq> ?B" using c unfolding Chains_def relation_of_def by auto
      have directed: "\<exists>H\<in>C. H \<le> inf F G" if "F\<in>C" "G\<in>C" for F G
      proof -
        have "F \<le> G \<or> G \<le> F" using c that unfolding Chains_def relation_of_def by auto
        then show ?thesis using that by (auto simp: inf_absorb1 inf_absorb2)
      qed
      have nontrivial: "Inf C \<noteq> bot"
        using eventually_Inf_base[OF False directed, of "\<lambda>_. False"] sub
        by (auto simp: trivial_limit_def)
      obtain G where g: "G\<in>C" using False by auto
      have "Inf C \<le> sequentially" by (rule Inf_lower2[OF g]) (use sub g in auto)
      with nontrivial show ?thesis by (rule_tac x="Inf C" in bexI) (auto intro: Inf_lower)
    qed
  qed
  then obtain U where u: "U\<in>?B" and mn: "\<forall>F\<in>?B. F \<le> U \<longrightarrow> F = U" by auto
  have proper: "U \<noteq> bot" and refine: "U \<le> sequentially" using u by auto
  have decide: "eventually P U \<or> eventually (\<lambda>n. \<not> P n) U" for P
  proof (rule disjCI)
    assume a: "\<not> eventually (\<lambda>n. \<not> P n) U"
    let ?V = "inf U (principal {n. P n})"
    have "?V \<noteq> bot" using a by (simp add: trivial_limit_def eventually_inf_principal)
    moreover have "?V \<le> sequentially" by (rule order_trans[OF inf_le1 refine])
    ultimately have "?V = U" using mn by auto
    moreover have "eventually P ?V" by (simp add: eventually_inf_principal)
    ultimately show "eventually P U" by simp
  qed
  show thesis by (rule that[OF proper refine]) (rule decide)
qed

lemma marginal_limit:
  fixes U :: "nat filter" and f :: "nat \<Rightarrow> real"
  assumes proper: "U \<noteq> bot" and decide: "\<And>P. eventually P U \<or> eventually (\<lambda>n. \<not> P n) U"
    and lo: "\<And>n. 0 \<le> f n" and hi: "\<And>n. f n \<le> 1"
  shows "(f \<longlongrightarrow> Lim U f) U"
proof -
  let ?L = "{r. eventually (\<lambda>n. r \<le> f n) U}"
  have zero: "0 \<in> ?L" by (intro CollectI eventuallyI lo)
  have bounded: "bdd_above ?L"
  proof (rule bdd_aboveI[where M=1])
    fix r assume "r \<in> ?L"
    then have "eventually (\<lambda>n. r \<le> 1) U"
      by (elim CollectE eventually_mono) (rule order_trans[OF _ hi], assumption)
    then show "r \<le> 1" by (simp add: proper)
  qed
  have lim: "(f \<longlongrightarrow> Sup ?L) U"
  proof (rule order_tendstoI)
    fix a assume a: "a < Sup ?L"
    obtain r where r: "r \<in> ?L" "a < r"
      by (rule less_cSupE[OF a]) (use zero in auto)
    show "eventually (\<lambda>n. a < f n) U"
      by (rule eventually_mono[OF r(1)[THEN CollectD]]) (rule less_le_trans[OF r(2)], assumption)
  next
    fix a assume a: "Sup ?L < a"
    have "a \<notin> ?L" using a cSup_upper[OF _ bounded, of a] by auto
    then show "eventually (\<lambda>n. f n < a) U"
      using decide[of "\<lambda>n. a \<le> f n"] by (simp add: not_le)
  qed
  show ?thesis by (simp only: tendsto_Lim[OF proper lim] lim)
qed

theorem asymptotic_mean:
  fixes p :: "nat \<Rightarrow> 'x set set \<Rightarrow> real"
  assumes prob: "\<And>n. finite_mass Pfin (p n)"
    and cones: "\<And>K. finite K \<Longrightarrow> eventually (\<lambda>n. p n (cone K) = 1) sequentially"
    and inv: "\<And>g A. g\<in>D \<Longrightarrow> A\<subseteq>Pfin \<Longrightarrow> ((\<lambda>n. p n (image g ` A) - p n A) \<longlongrightarrow> 0) sequentially"
  shows "extensively_amenable D"
proof -
  obtain U where proper: "U \<noteq> bot" and refine: "U \<le> sequentially"
    and decide: "\<And>P. eventually P U \<or> eventually (\<lambda>n. \<not> P n) U"
    by (rule marginal_filter) (rule that, assumption+)
  let ?m = "\<lambda>A. Lim U (\<lambda>n. p n A)"
  have limit: "((\<lambda>n. p n A) \<longlongrightarrow> ?m A) U" if a: "A \<subseteq> Pfin" for A
  proof (rule marginal_limit[OF proper])
    show "eventually P U \<or> eventually (\<lambda>n. \<not> P n) U" for P by (rule decide)
    show "0 \<le> p n A" for n by (rule finite_mass.positive[OF prob a])
    show "p n A \<le> 1" for n
      using finite_mass.monotone_mass[OF prob[of n] a order_refl]
      by (simp add: finite_mass.one[OF prob])
  qed
  have mass: "finite_mass Pfin ?m"
  proof
    show "?m Pfin = 1"
      by (rule tendsto_Lim[OF proper], intro tendsto_eventually eventuallyI finite_mass.one[OF prob])
    show "0 \<le> ?m A" if a: "A \<subseteq> Pfin" for A
      by (rule tendsto_lowerbound[OF limit[OF a] _ proper])
         (intro eventuallyI finite_mass.positive[OF prob a])
    show "?m (A\<union>B) = ?m A + ?m B"
      if a: "A\<subseteq>Pfin" and b: "B\<subseteq>Pfin" and d: "A\<inter>B={}" for A B
    proof -
      have add: "p n (A\<union>B) = p n A + p n B" for n
        by (rule finite_mass.add[OF prob a b d])
      have "((\<lambda>n. p n (A\<union>B)) \<longlongrightarrow> ?m A + ?m B) U"
        by (simp only: add tendsto_add[OF limit[OF a] limit[OF b]])
      then show ?thesis by (rule tendsto_Lim[OF proper])
    qed
  qed
  have full: "?m (cone K) = 1" if k: "finite K" for K
    by (rule tendsto_Lim[OF proper], rule tendsto_mono[OF refine], rule tendsto_eventually)
       (rule cones[OF k])
  have fixed: "?m (image g ` A) = ?m A" if g: "g\<in>D" and a: "A\<subseteq>Pfin" for g A
  proof -
    have b: "image g ` A \<subseteq> Pfin" using a by auto
    have "?m (image g ` A) - ?m A = 0"
      by (rule tendsto_unique[OF proper tendsto_diff[OF limit[OF b] limit[OF a]]
          tendsto_mono[OF refine inv[OF g a]]])
    then show ?thesis by simp
  qed
  show ?thesis unfolding extensively_amenable_def extensive_mean_def
    by (rule exI[of _ ?m], intro conjI mass allI impI ballI full fixed, assumption+)
qed

end
