theory Ledger_Bound
  imports Periodic_Rows
begin

section \<open>Reading the countably many checks\<close>

definition parity_at :: "('a \<Rightarrow> nat) \<Rightarrow> 'a set \<Rightarrow> nat \<Rightarrow> bool" where
  "parity_at h A k = odd (card {a\<in>A. h a < k})"

lemma parity_limit:
  assumes f: "finite A"
  shows "eventually (\<lambda>k. parity_at h A k = odd (card A)) sequentially"
proof -
  have e: "eventually (\<lambda>k. \<forall>a\<in>A. h a < k) sequentially"
    by (rule eventually_ball_finite[OF f]) (simp add: eventually_gt_at_top)
  show ?thesis using e
  proof eventually_elim
    case (elim k)
    then have "{a\<in>A. h a < k} = A" by auto
    then show ?case by (simp add: parity_at_def)
  qed
qed

lemma node_readout:
  assumes fa: "finite A" and fb: "finite B"
      and cost: "weyl_le (\<lambda>k. parity_at h A k \<noteq> parity_at g B k) M"
      and strict: "M<1"
  shows "odd (card A) = odd (card B)"
proof -
  have "eventually (\<lambda>k. (parity_at h A k \<noteq> parity_at g B k) =
                         (odd (card A) \<noteq> odd (card B))) sequentially"
    using parity_limit[OF fa, of h] parity_limit[OF fb, of g] by eventually_elim auto
  then show ?thesis using eventual_bit[OF cost strict] by blast
qed

lemma vertex_readout:
  assumes fa: "finite A" and cost: "weyl_le (\<lambda>k. parity_at h A k \<noteq> b) M"
      and strict: "M<1"
  shows "odd (card A) = b"
proof -
  have "eventually (\<lambda>k. (parity_at h A k \<noteq> b) = (odd (card A) \<noteq> b)) sequentially"
    using parity_limit[OF fa, of h] by eventually_elim auto
  then show ?thesis using eventual_bit[OF cost strict] by blast
qed

definition row_spec ::
  "nat \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "row_spec b a D F P \<longleftrightarrow>
    (let len = max b (sum a F)
     in (\<forall>s. P (s+len) = P s) \<and> hits P 0 len = sum a (F \<inter> D))"

lemma read_charges:
  fixes b :: nat and a :: "'a \<Rightarrow> nat"
  assumes pos: "0<b" and f: "finite D" and m: "M<1"
      and reported: "\<And>F. finite F \<Longrightarrow> F \<subseteq> D \<Longrightarrow> row_spec b a D F (P F)"
      and cost: "\<And>F. finite F \<Longrightarrow> F \<subseteq> D \<Longrightarrow> weyl_le (P F) M"
  shows "(\<Sum>i\<in>D. real (a i) / real b) \<le> M"
proof -
  have self: "D \<subseteq> D" by simp
  have row: "row_spec b a D D (P D)" by (rule reported[OF f self])
  have h: "hits (P D) 0 (max b (sum a D)) = sum a D"
    using row by (simp add: row_spec_def Let_def)
  have per: "\<And>s. P D (s + max b (sum a D)) = P D s"
    using row by (simp add: row_spec_def Let_def)
  have "real (sum a D) / real b \<le> M"
    by (rule charge_period[OF pos cost[OF f self] m h]) (rule per)
  then show ?thesis by (simp add: sum_divide_distrib)
qed

section \<open>Soundness for arbitrary changes in the two records\<close>

theorem (in priced_tree) ledger_bound:
  fixes D R :: "nat \<Rightarrow> 'a set"
    and g :: "nat \<Rightarrow> 'a \<Rightarrow> 't" and h :: "nat \<Rightarrow> 'a \<Rightarrow> nat"
    and den :: "nat \<Rightarrow> nat" and a :: "nat \<Rightarrow> 't \<Rightarrow> nat"
    and rows :: "nat \<Rightarrow> 'a set \<Rightarrow> nat \<Rightarrow> bool"
  assumes raw: "\<And>n. D n \<subseteq> R n"
      and legal: "\<And>n i. i \<in> R n \<Longrightarrow> g n i \<in> T n"
      and den: "\<And>n. 0 < den n"
      and charges: "\<And>n t. w n t = real (a n t) / real (den n)"
      and coding: "\<And>n F. finite F \<Longrightarrow> F \<subseteq> R n \<Longrightarrow>
            row_spec (den n) (a n \<circ> g n) (D n) F (rows n F)"
      and blocks: "\<And>n F. finite F \<Longrightarrow> F \<subseteq> D n \<Longrightarrow> \<exists>s. \<forall>j<card F. wide (s+j)"
      and strict: "M < 1"
      and width: "weyl_le wide M"
      and node: "\<And>n t. weyl_le (\<lambda>k.
         parity_at (h n) {i\<in>D n. g n i=t} k \<noteq>
         parity_at (h (Suc n)) {j\<in>D (Suc n). p n (g (Suc n) j)=t} k) M"
      and endpoint: "\<And>n U. weyl_le (\<lambda>k.
         parity_at (h n) (crosses (D n) (l n \<circ> g n) (r n \<circ> g n) U) k \<noteq>
         ((pr n x \<in> U) \<noteq> (pr n y \<in> U))) M"
      and budget: "\<And>n F. finite F \<Longrightarrow> F \<subseteq> R n \<Longrightarrow> weyl_le (rows n F) M"
  shows "d x y \<le> M"
proof -
  have bounded: "\<exists>B. \<forall>n. finite (D n) \<and> card (D n) \<le> B"
    by (rule width_from_windows[OF width strict]) (rule blocks, assumption+)
  then obtain B where fin: "\<And>n. finite (D n)" and cap: "\<And>n. card (D n) \<le> B"
    by blast
  show ?thesis
  proof (rule changes_bound[where g=g and D=D and B=B])
    fix n
    show "finite (D n)" by (rule fin)
    show "card (D n) \<le> B" by (rule cap)
    show "\<And>i. i \<in> D n \<Longrightarrow> g n i \<in> T n" by (rule legal) (use raw in auto)
    show "\<And>t. t \<in> T n \<Longrightarrow> 0 \<le> w n t" unfolding charges by simp
    show "\<And>t. odd (card {i\<in>D n. g n i=t}) =
                odd (card {j\<in>D (Suc n). p n (g (Suc n) j)=t})"
      by (rule node_readout[where h="h n" and g="h (Suc n)" and M=M])
         (simp add: fin, simp add: fin, rule node, rule strict)
    show "ends_at (D n) (l n \<circ> g n) (r n \<circ> g n) (pr n x) (pr n y)"
      unfolding ends_at_def
      by (intro allI, rule vertex_readout[where h="h n" and M=M])
         (rule crosses_finite[OF fin], rule endpoint, rule strict)
    have "(\<Sum>i\<in>D n. real ((a n \<circ> g n) i) / real (den n)) \<le> M"
    proof (rule read_charges[where P="rows n", OF den fin strict])
      fix F
      assume f: "finite F" and sub: "F \<subseteq> D n"
      have s: "F \<subseteq> R n" by (rule subset_trans[OF sub raw])
      show "row_spec (den n) (a n \<circ> g n) (D n) F (rows n F)"
        by (rule coding[OF f s])
      show "weyl_le (rows n F) M" by (rule budget[OF f s])
    qed
    then show "(\<Sum>i\<in>D n. w n (g n i)) \<le> M" by (simp add: charges)
  qed
qed

end

