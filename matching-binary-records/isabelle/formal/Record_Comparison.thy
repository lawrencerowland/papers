theory Record_Comparison
  imports Canonical_Array
begin

section \<open>Two independent records and their bitwise difference\<close>

definition changes :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set" where
  "changes A B = {i. (i\<in>A) \<noteq> (i\<in>B)}"

lemma changes_law [simp]: "i \<in> changes A B \<longleftrightarrow> (i\<in>A) \<noteq> (i\<in>B)"
  by (simp add: changes_def)

lemma changes_self [simp]: "changes A (changes A B) = B"
  by auto

lemma changes_twice [simp]: "changes (changes A B) B = A"
  by auto

lemma changes_within: "A \<subseteq> F \<Longrightarrow> B \<subseteq> F \<Longrightarrow> changes A B \<subseteq> F"
  by auto

lemma changes_filter:
  "{i\<in>changes A B. P i} = changes {i\<in>A. P i} {i\<in>B. P i}"
  by auto

lemma parity_changes:
  assumes a: "finite A" and b: "finite B"
  shows "odd (card (changes A B)) = (odd (card A) \<noteq> odd (card B))"
proof -
  have union: "changes A B = (A-B) \<union> (B-A)" by auto
  have c: "card (changes A B) = card (A-B) + card (B-A)"
    unfolding union by (rule card_Un_disjoint) (use a b in \<open>auto intro!: arg_cong[where f=card]\<close>)
  have l: "card A = card (A-B) + card (A \<inter> B)"
    by (subst card_Un_disjoint[symmetric]) (use a b in \<open>auto intro!: arg_cong[where f=card]\<close>)
  have r: "card B = card (B-A) + card (A \<inter> B)"
    by (subst card_Un_disjoint[symmetric]) (use a b in \<open>auto intro!: arg_cong[where f=card]\<close>)
  show ?thesis unfolding c l r by auto
qed

lemma finite_prefix:
  assumes inj: "inj_on h R" and within: "U \<subseteq> R"
  shows "finite {i\<in>U. h i < (k::nat)}"
proof -
  have eq: "{i\<in>U. h i < k} = h -` {..<k} \<inter> U" by auto
  show ?thesis unfolding eq by (rule finite_vimage_IntI[OF finite_lessThan inj_on_subset[OF inj within]])
qed

lemma running_xor:
  assumes inj: "inj_on h R" and left: "U \<subseteq> R" and right: "V \<subseteq> R"
  shows "parity_at h (changes U V) k = (parity_at h U k \<noteq> parity_at h V k)"
  unfolding parity_at_def changes_filter
  by (rule parity_changes[OF finite_prefix[OF inj left] finite_prefix[OF inj right]])

lemma placed_xor:
  "placed W (\<lambda>n. changes (U n) (V n)) k = (placed W U k \<noteq> placed W V k)"
  by (cases "W k") (auto simp: placed_def split: prod.splits)

lemma flagged_xor:
  "flagged (changes A B) p = (flagged A p \<noteq> flagged B p)"
  by (cases p) auto

lemma price_xor:
  "price_word b a F (changes U V) k = (price_word b a F U k \<noteq> price_word b a F V k)"
  by (simp only: price_word_def cycle_word_def flagged_xor)

lemma bool_xor:
  "((a \<noteq> b) \<noteq> (c \<noteq> d)) = ((a \<noteq> c) \<noteq> (b \<noteq> d))" for a b c d :: bool
  by blast

end
