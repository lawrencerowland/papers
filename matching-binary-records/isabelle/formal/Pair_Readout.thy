theory Pair_Readout
  imports Record_Comparison
begin

section \<open>The same rows, now evaluated on each record separately\<close>

definition delta :: "(nat \<Rightarrow> 'a set) \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> nat \<Rightarrow> 'a set" where
  "delta U V n = changes (U n) (V n)"

context schedule
begin

definition legal :: "(nat \<Rightarrow> 'a set) \<Rightarrow> bool" where
  "legal U \<longleftrightarrow> (\<forall>n. U n \<subseteq> R n)"

definition node_word :: "(nat \<Rightarrow> 'a set) \<Rightarrow> nat \<Rightarrow> 't \<Rightarrow> nat \<Rightarrow> bool" where
  "node_word U n t k =
      (parity_at (h n) {i\<in>U n. g n i=t} k \<noteq>
       parity_at (h (Suc n)) {j\<in>U (Suc n). p n (g (Suc n) j)=t} k)"

definition cut_word :: "'v \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> nat \<Rightarrow> 'w set \<Rightarrow> nat \<Rightarrow> bool" where
  "cut_word x U n C k =
    (parity_at (h n) (crosses (U n) (l n \<circ> g n) (r n \<circ> g n) C) k \<noteq>
       (pr n x \<in> C))"

definition quote_word :: "(nat \<Rightarrow> 'a set) \<Rightarrow> nat \<Rightarrow> 'a set \<Rightarrow> nat \<Rightarrow> bool" where
  "quote_word U n F = price_word (den n) (a n \<circ> g n) F (U n)"

definition record_bound ::
  "'v \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> 'v \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> (nat \<times> 'a set) set \<Rightarrow> real \<Rightarrow> bool" where
  "record_bound x U y V A M \<longleftrightarrow>
     weyl_le (\<lambda>k. placed W U k \<noteq> placed W V k) M \<and>
     (\<forall>n t. weyl_le (\<lambda>k. node_word U n t k \<noteq> node_word V n t k) M) \<and>
     (\<forall>n C. weyl_le (\<lambda>k. cut_word x U n C k \<noteq> cut_word y V n C k) M) \<and>
     (\<forall>n F. (n,F) \<in> A \<longrightarrow> finite F \<longrightarrow> F \<subseteq> R n \<longrightarrow>
          weyl_le (\<lambda>k. quote_word U n F k \<noteq> quote_word V n F k) M)"

lemma lawful_delta:
  assumes "legal U" "legal V"
  shows "legal (delta U V)"
  unfolding legal_def delta_def by (intro allI changes_within) (use assms in \<open>simp_all add: legal_def\<close>)

lemma filtered_delta:
  assumes u: "legal U" and v: "legal V"
  shows "parity_at (h n) {i\<in>delta U V n. P i} k =
        (parity_at (h n) {i\<in>U n. P i} k \<noteq> parity_at (h n) {i\<in>V n. P i} k)"
  unfolding delta_def changes_filter
  by (rule running_xor[OF indices]) (use u v in \<open>unfold legal_def, blast\<close>)+

lemma node_delta:
  assumes u: "legal U" and v: "legal V"
  shows "(node_word U n t k \<noteq> node_word V n t k) =
      (parity_at (h n) {i\<in>delta U V n. g n i=t} k \<noteq>
       parity_at (h (Suc n)) {j\<in>delta U V (Suc n). p n (g (Suc n) j)=t} k)"
  unfolding node_word_def filtered_delta[OF u v] by (rule bool_xor)

lemma cut_delta:
  assumes u: "legal U" and v: "legal V"
  shows "(cut_word x U n C k \<noteq> cut_word y V n C k) =
         (parity_at (h n) (crosses (delta U V n) (l n \<circ> g n) (r n \<circ> g n) C) k \<noteq>
         ((pr n x \<in> C) \<noteq> (pr n y \<in> C)))"
  unfolding cut_word_def crosses_def filtered_delta[OF u v] by (rule bool_xor)

lemma read_pair:
  assumes u: "legal U" and v: "legal V"
  shows "record_bound x U y V A M \<longleftrightarrow>
          balances x y (delta U V) M \<and> charges_le (delta U V) A M"
proof -
  have wt: "\<And>k. (placed W U k \<noteq> placed W V k) = placed W (delta U V) k"
    by (simp only: delta_def[abs_def] placed_xor)
  have quote: "\<And>n F k. (quote_word U n F k \<noteq> quote_word V n F k) =
      price_word (den n) (a n \<circ> g n) F (delta U V n) k"
    by (simp only: quote_word_def delta_def price_xor)
  show ?thesis
    unfolding record_bound_def balances_def charges_le_def wt
              node_delta[OF u v] cut_delta[OF u v] quote
    by (simp only: conj_assoc)
qed

theorem all_pairs_lower:
  assumes unit: "d x y \<le> 1" and u: "legal U" and v: "legal V"
      and cap: "record_bound x U y V UNIV M"
  shows "d x y \<le> M"
proof -
  have h: "audit x y (delta U V) M"
    using cap unfolding read_pair[OF u v] audit_def .
  show ?thesis by (rule no_shortcut[OF _ h unit])
    (use lawful_delta[OF u v] in \<open>simp add: legal_def\<close>)
qed

end
end
