theory Weyl_Windows
  imports Parity_Projection
begin

section \<open>A one-sided Weyl bound for a binary mismatch stream\<close>

definition hits :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "hits P s m = (\<Sum>j<m. if P (s+j) then 1 else 0)"

definition weyl_le :: "(nat \<Rightarrow> bool) \<Rightarrow> real \<Rightarrow> bool" where
  "weyl_le P M \<longleftrightarrow>
    (\<forall>a>M. \<exists>m>0. \<forall>s. real (hits P s m) \<le> a * real m)"

lemma hits_zero [simp]: "hits P s 0 = 0"
  by (simp add: hits_def)

lemma hits_Suc:
  "hits P s (Suc m) = hits P s m + (if P (s+m) then 1 else 0)"
  by (simp add: hits_def)

lemma hits_le: "hits P s m \<le> m"
  by (induction m) (simp_all add: hits_Suc)

lemma hits_all:
  assumes "\<And>j. j<m \<Longrightarrow> P (s+j)"
  shows "hits P s m = m"
  using assms by (induction m) (auto simp add: hits_Suc)

lemma hits_none:
  assumes "\<And>j. j<m \<Longrightarrow> \<not>P (s+j)"
  shows "hits P s m = 0"
  using assms by (induction m) (auto simp add: hits_Suc)

lemma hits_add: "hits P s (m+k) = hits P s m + hits P (s+m) k"
  by (induction k) (simp_all add: hits_Suc add.assoc)

lemma hits_multi:
  assumes ub: "\<And>s. real (hits P s m) \<le> a * real m"
  shows "real (hits P s (m*k)) \<le> a * real (m*k)"
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  have h: "real (hits P s (m*k) + hits P (s+m*k) m) \<le> a * real (m*k) + a * real m"
    unfolding of_nat_add by (rule add_mono[OF Suc ub])
  have eq: "m * Suc k = m*k + m" by simp
  show ?case unfolding eq hits_add using h by (simp add: algebra_simps)
qed

lemma no_full_block:
  assumes cost: "weyl_le P M" and small: "M < 1"
  obtains m where "m > 0" "\<And>s. hits P s m < m"
proof -
  let ?a = "(1+M)/2"
  have gap1: "M < ?a" using small by (simp add: field_simps)
  have gap2: "?a < 1" using small by (simp add: field_simps)
  obtain m where m: "m>0" and cap: "\<forall>s. real (hits P s m) \<le> ?a * real m"
    using cost gap1 unfolding weyl_le_def by blast
  have below: "hits P s m < m" for s
  proof -
    have "real (hits P s m) \<le> ?a * real m" using cap by blast
    also have "\<dots> < 1 * real m" by (rule mult_strict_right_mono[OF gap2]) (simp add: m)
    finally show ?thesis by simp
  qed
  show thesis by (rule that[OF m below])
qed

lemma eventual_bit:
  assumes cost: "weyl_le P M" and small: "M < 1"
      and flag: "eventually (\<lambda>k. P k = b) sequentially"
  shows "\<not> b"
proof
  assume b: b
  obtain s where all: "\<And>k. s \<le> k \<Longrightarrow> P k" using b flag unfolding eventually_sequentially by auto
  obtain m where stop: "\<And>t. hits P t m < m" using no_full_block[OF cost small] by blast
  have "hits P s m = m" by (rule hits_all) (rule all, simp)
  then show False using stop[of s] by simp
qed

lemma width_from_windows:
  assumes cost: "weyl_le P M" and small: "M < 1"
      and blocks: "\<And>n F. finite F \<Longrightarrow> F \<subseteq> D n \<Longrightarrow> \<exists>s. \<forall>j<card F. P (s+j)"
  shows "\<exists>B. \<forall>n. finite (D n) \<and> card (D n) \<le> B"
proof -
  obtain m where stop: "\<And>s. hits P s m < m" using no_full_block[OF cost small] by blast
  have bounded: "card F \<le> m" if sub: "F \<subseteq> D n" and fin: "finite F" for F n
  proof (rule ccontr)
    assume big: "\<not> card F \<le> m"
    obtain s where h: "\<forall>j<card F. P (s+j)" using blocks[OF fin sub] by blast
    have "hits P s m = m" by (rule hits_all) (use h big in auto)
    then show False using stop[of s] by simp
  qed
  show ?thesis by (intro exI[of _ m] allI finite_if_finite_subsets_card_bdd) (rule bounded)
qed

end
