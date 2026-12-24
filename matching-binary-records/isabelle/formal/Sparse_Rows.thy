theory Sparse_Rows
  imports Closed_Branches
begin

section \<open>A sufficient condition for Weyl distance zero\<close>

lemma weyl_mono:
  "weyl_le P M \<Longrightarrow> M \<le> L \<Longrightarrow> weyl_le P L"
  unfolding weyl_le_def using le_less_trans by blast

lemma weyl_one: "weyl_le P 1"
proof (unfold weyl_le_def, intro allI impI)
  fix a :: real
  assume a: "1 < a"
  have "real (hits P s 1) \<le> a * real 1" for s
    using a hits_le[of P s 1] by simp
  then show "\<exists>m>0. \<forall>s. real (hits P s m) \<le> a * real m"
    by (rule_tac x=1 in exI) simp
qed

lemma hits_copies:
  assumes ub: "\<And>t. s \<le> t \<Longrightarrow> hits P t m \<le> 1"
  shows "hits P s (m*k) \<le> k"
proof (induction k)
  case 0
  show ?case by simp
next
  case (Suc k)
  have "hits P s (m*k) + hits P (s+m*k) m \<le> k+1"
    by (rule add_mono[OF Suc ub]) simp
  moreover have eq: "m * Suc k = m*k + m" by simp
  ultimately show ?case unfolding eq hits_add by simp
qed

lemma sparse_zero:
  assumes sep: "\<And>m. \<exists>K. \<forall>s\<ge>K. hits P s m \<le> 1"
  shows "weyl_le P 0"
proof (unfold weyl_le_def, intro allI impI)
  fix a :: real
  assume a: "0 < a"
  obtain m where h: "2/a < real m" using reals_Archimedean2 by blast
  have factor: "2 < a * real m" using h a by (simp add: divide_less_eq mult.commute)
  have mp: "m>0" using factor by (cases m) auto
  obtain K where K: "\<And>s. K\<le>s \<Longrightarrow> hits P s m \<le> 1" using sep[of m] by blast
  let ?n = "K + m * (Suc K)"
  have np: "?n>0" using mp by simp
  have bd: "real (hits P s ?n) \<le> a * real ?n" for s
  proof -
    have tail: "hits P (s+K) (m * (Suc K)) \<le> Suc K"
      by (rule hits_copies) (rule K, simp)
    have cnt: "hits P s ?n \<le> K + Suc K"
      by (subst hits_add) (rule add_mono[OF hits_le tail])
    have "real (hits P s ?n) \<le> real (K + Suc K)" by (rule of_nat_mono[OF cnt])
    also have "\<dots> \<le> 2 * real (Suc K)" unfolding mult_2 of_nat_add by (rule add_right_mono) simp
    also have "\<dots> \<le> (a * real m) * real (Suc K)"
      by (rule mult_right_mono[OF less_imp_le[OF factor]]) simp
    also have "\<dots> = a * real (m * Suc K)" by (simp only: of_nat_mult mult.assoc)
    also have "\<dots> \<le> a * real ?n" by (rule mult_left_mono) (rule of_nat_mono, simp, rule less_imp_le[OF a])
    finally show ?thesis .
  qed
  show "\<exists>m>0. \<forall>s. real (hits P s m) \<le> a * real m"
    by (rule exI[of _ ?n], rule conjI[OF np], rule allI, rule bd)
qed

lemma eventually_exact:
  assumes ev: "eventually (\<lambda>i. \<not> P i) sequentially"
  shows "weyl_le P 0"
proof -
  obtain K where clean: "\<And>t. K \<le> t \<Longrightarrow> \<not> P t" using ev unfolding eventually_sequentially by blast
  have "hits P s m = 0" if "K\<le>s" for s m by (rule hits_none) (rule clean, use that in simp)
  then show ?thesis by (intro sparse_zero exI[of _ K]) simp
qed

section \<open>One block for every finite set of positions in a level\<close>

definition placed :: "(nat \<Rightarrow> (nat \<times> 'a) option) \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> nat \<Rightarrow> bool" where
  "placed W D k \<longleftrightarrow> (\<exists>n i. W k = Some (n,i) \<and> i \<in> D n)"

definition contains_blocks :: "(nat \<Rightarrow> 'a set) \<Rightarrow> (nat \<Rightarrow> (nat \<times> 'a) option) \<Rightarrow> bool" where
  "contains_blocks R W \<longleftrightarrow>
    (\<forall>n F. finite F \<longrightarrow> F \<subseteq> R n \<longrightarrow> (\<exists>s. \<forall>j<card F. \<exists>i\<in>F. W (s+j) = Some (n,i)))"

definition growing_gaps :: "(nat \<Rightarrow> (nat \<times> 'a) option) \<Rightarrow> bool" where
  "growing_gaps W \<longleftrightarrow> (\<forall>m. \<exists>K. \<forall>s\<ge>K. \<forall>j<m. \<forall>k<m. \<forall>n i n' i'.
      W (s+j) = Some (n,i) \<longrightarrow> W (s+k) = Some (n',i') \<longrightarrow>
      n = n' \<and> (i = i' \<longrightarrow> j = k))"

lemma full_window:
  assumes blocks: "contains_blocks R W" and raw: "D n \<subseteq> R n"
      and f: "finite F" and d: "F \<subseteq> D n"
  shows "\<exists>s. \<forall>j<card F. placed W D (s+j)"
proof -
  have sub: "F \<subseteq> R n" by (rule subset_trans[OF d raw])
  obtain s where h: "\<forall>j<card F. \<exists>i\<in>F. W (s+j) = Some (n,i)"
    using blocks f sub unfolding contains_blocks_def by blast
  show ?thesis by (rule exI[of _ s]) (use h d in \<open>unfold placed_def, blast\<close>)
qed

lemma single_hit:
  assumes sep: "\<And>j k. j<m \<Longrightarrow> k<m \<Longrightarrow> P (s+j) \<Longrightarrow> P (s+k) \<Longrightarrow> j=k"
  shows "hits P s m \<le> 1"
  using sep
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  show ?case
  proof (cases "P (s+m)")
    case True
    have "hits P s m = 0"
    proof (rule hits_none)
      fix j
      assume j: "j<m"
      show "\<not> P (s+j)" using Suc.prems[of j m] j True by auto
    qed
    then show ?thesis by (simp add: hits_Suc)
  next
    case False
    have "hits P s m \<le> 1" by (rule Suc.IH) (rule Suc.prems, auto)
    then show ?thesis by (simp add: hits_Suc False)
  qed
qed

lemma single_lane_free:
  assumes gaps: "growing_gaps W"
  shows "weyl_le (placed W (\<lambda>n. {e n})) 0"
proof (rule sparse_zero)
  fix m
  obtain K where far: "\<And>s j k n i n' i'. K\<le>s \<Longrightarrow> j<m \<Longrightarrow> k<m \<Longrightarrow>
      W (s+j) = Some (n,i) \<Longrightarrow> W (s+k) = Some (n',i') \<Longrightarrow> n = n' \<and> (i = i' \<longrightarrow> j = k)"
    using gaps unfolding growing_gaps_def by metis
  show "\<exists>K. \<forall>s\<ge>K. hits (placed W (\<lambda>n. {e n})) s m \<le> 1"
  proof (rule exI[of _ K], intro allI impI)
    fix s
    assume s: "K\<le>s"
    show "hits (placed W (\<lambda>n. {e n})) s m \<le> 1"
    proof (rule single_hit)
      fix j k
      assume j: "j<m" and k: "k<m"
        and a: "placed W (\<lambda>n. {e n}) (s+j)" and b: "placed W (\<lambda>n. {e n}) (s+k)"
      obtain n where u: "W (s+j) = Some (n,e n)" using a unfolding placed_def by auto
      obtain t where v: "W (s+k) = Some (t,e t)" using b unfolding placed_def by auto
      show "j=k" using far[OF s j k u v] by auto
    qed
  qed
qed

end

