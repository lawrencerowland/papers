theory Recovered_Path
  imports One_Branch
begin

section \<open>All checks forced on the image of the empty branch\<close>

definition checks :: "ticket set \<Rightarrow> nat \<Rightarrow> vertex \<Rightarrow> vertex \<Rightarrow> real \<Rightarrow> (nat \<Rightarrow> place set) \<Rightarrow> bool" where
  "checks F k x y t D \<longleftrightarrow> (\<forall>n. finite (D n) \<and> D n \<subseteq> places F n \<and>
      (\<forall>i. abs (meter k x n {} {} i - meter k y n (D n) (D (Suc n)) i) \<le> t))"

lemma one_empty_branch:
  assumes hit: "admission (space_table F k x) (space_table F k y) t" and t: "t<1"
  shows "\<exists>D. checks F k x y t D"
proof -
  obtain f where c: "close_table (report F k x) (report F k y) f t"
    by (rule extract_map[OF hit]) (rule that, assumption)
  interpret M: small_map "report F k x" "report F k y" f t
    by standard (rule report_bounds, rule report_bounds, rule t, rule c)
  obtain H where path: "\<And>m. M.on_data (replicate m bot) = map H [0..<m]"
    by (rule M.extract_branch[where z=bot]) (rule that, assumption)
  let ?D = "\<lambda>n. entries F n (H n)"
  have start: "report F k x (replicate (n+2) bot) (to_nat i) = meter k x n {} {} i" for n i
    by (subst report_at[where n=n]) (simp_all del: replicate_Suc)
  have cmp: "abs (meter k x n {} {} i - meter k y n (?D n) (?D (Suc n)) i) \<le> t" for n i
    using M.read_values[of "replicate (n+2) bot" "to_nat i"] unfolding path start report_branch .
  show ?thesis
    by (rule exI[of _ ?D], unfold checks_def, intro allI conjI fin_entries cmp)
       (auto simp: entries_def)
qed

locale matched_path =
  fixes F :: "ticket set" and k::nat and x y::vertex and t::real and D::"nat \<Rightarrow> place set"
  assumes ch: "checks F k x y t D" and pos: "0<k" and small: "t<1"
begin

lemma inspects:
  "abs (meter k x n {} {} i - meter k y n (D n) (D (Suc n)) i) \<le> t"
  using ch unfolding checks_def by blast

lemma fin: "finite (D n)" using ch unfolding checks_def by blast

lemma valid_node: "i\<in>D n \<Longrightarrow> decode n i \<in> front n ` F"
  by (rule places_legal) (use ch in \<open>unfold checks_def, blast\<close>)

lemma bound_count: "real (card (D n))/real k \<le> t"
proof -
  have h: "abs (min 1 (real (card (D n))/real k)) \<le> t"
    using inspects[of n mass_dial] by simp
  show ?thesis using h small by (auto simp: min_def split: if_splits; linarith)
qed

lemma cap: "card (D n) \<le> k"
proof -
  have "real (card (D n))/real k < 1" by (rule le_less_trans[OF bound_count small])
  then show ?thesis using pos by (simp add: divide_less_eq)
qed

lemma bill: "(\<Sum>i\<in>D n. rate n (decode n i)) \<le> t"
proof -
  have h: "abs (min 1 (sum (tariff n) (D n))) \<le> t"
    using inspects[of n bill_dial] by simp
  have "sum (tariff n) (D n) \<le> t" using h small
    by (auto simp: min_def split: if_splits; linarith)
  then show ?thesis by (simp add: tariff_def)
qed

lemma exact_bits:
  assumes "abs (bit_price a - bit_price b) \<le> t"
  shows "a=b"
  using small assms unfolding bit_price_def by (cases a; cases b; simp_all)

end
end
