theory Price_Words
  imports Sparse_Rows
begin

section \<open>Realising the price rows with copies of individual bits\<close>

definition flagged :: "'a set \<Rightarrow> 'a option \<Rightarrow> bool" where
  "flagged D a \<longleftrightarrow> (\<exists>z\<in>D. a = Some z)"

lemma mark_none [simp]: "\<not> flagged D None"
  by (simp add: flagged_def)

lemma mark_some [simp]: "flagged D (Some z) = (z \<in> D)"
  by (auto simp: flagged_def)

definition packed :: "('a \<Rightarrow> nat) \<Rightarrow> 'a set \<Rightarrow> 'a option list \<Rightarrow> bool" where
  "packed a F xs \<longleftrightarrow> length xs = sum a F \<and>
         (\<forall>D. length (filter (flagged D) xs) = sum a (F \<inter> D))"

lemma pack_exists:
  assumes "finite F"
  shows "\<exists>xs. packed a F xs"
  using assms
proof (induction F rule: finite_induct)
  case empty
  then show ?case by (rule_tac x="[]" in exI) (simp add: packed_def)
next
  case (insert i F)
  obtain xs where xs: "packed a F xs" using insert.IH by blast
  let ?ys = "replicate (a i) (Some i) @ xs"
  have len: "length ?ys = sum a (insert i F)"
    using xs insert.hyps by (simp add: packed_def)
  have cnt: "length (filter (flagged D) ?ys) = sum a (insert i F \<inter> D)" for D
  proof -
    have "insert i F \<inter> D = (if i\<in>D then insert i (F \<inter> D) else F \<inter> D)" by auto
    then show ?thesis using insert.hyps xs
      by (cases "i\<in>D") (simp_all add: packed_def filter_replicate)
  qed
  show ?case unfolding packed_def by (rule exI[of _ ?ys], rule conjI[OF len], rule allI, rule cnt)
qed

definition slots :: "nat \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> 'a set \<Rightarrow> 'a option list" where
  "slots b a F = ((SOME xs. packed a F xs) @ replicate (b - sum a F) None)"

lemma slots_correct:
  assumes f: "finite F"
  shows "length (slots b a F) = max b (sum a F)"
        "length (filter (flagged D) (slots b a F)) = sum a (F \<inter> D)"
proof -
  have p: "packed a F (SOME xs. packed a F xs)" by (rule someI_ex[OF pack_exists[OF f]])
  then show "length (slots b a F) = max b (sum a F)"
    by (simp add: slots_def packed_def max_def)
  show "length (filter (flagged D) (slots b a F)) = sum a (F \<inter> D)"
    using p by (simp add: slots_def packed_def filter_replicate)
qed

definition cycle_word :: "'a option list \<Rightarrow> 'a set \<Rightarrow> nat \<Rightarrow> bool" where
  "cycle_word xs D k = flagged D (xs ! (k mod length xs))"

lemma cycle_count:
  "hits (cycle_word xs D) 0 (length xs) = length (filter (flagged D) xs)"
proof -
  let ?p = "\<lambda>j. flagged D (xs ! j)"
  have "hits (cycle_word xs D) 0 (length xs) =
       (\<Sum>j<length xs. if ?p j then 1 else 0)"
    unfolding hits_def by (rule sum.cong) (simp_all add: cycle_word_def)
  also have "\<dots> = card {j\<in>{..<length xs}. ?p j}"
    by (simp only: card_eq_sum sum.inter_filter finite_lessThan)
  also have "\<dots> = length (filter (flagged D) xs)"
    by (simp add: length_filter_conv_card)
  finally show ?thesis .
qed

definition price_word :: "nat \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> nat \<Rightarrow> bool" where
  "price_word b a F D = cycle_word (slots b a F) D"

lemma price_word_correct:
  assumes f: "finite F"
  shows "row_spec b a D F (price_word b a F D)"
proof -
  have len: "max b (sum a F) = length (slots b a F)"
    using slots_correct(1)[OF f] by simp
  have per: "cycle_word xs D (s+length xs) = cycle_word xs D s" for xs s
    by (simp add: cycle_word_def)
  show ?thesis unfolding price_word_def row_spec_def Let_def len
    by (simp only: per cycle_count slots_correct(2)[OF f]) simp
qed

lemma price_word_bound:
  assumes f: "finite F" and b: "0<b"
      and cap: "real (a i) / real b \<le> M"
  shows "weyl_le (price_word b a F {i}) M"
proof -
  let ?P = "price_word b a F {i}"
  let ?L = "max b (sum a F)"
  have spec: "row_spec b a {i} F ?P" by (rule price_word_correct[OF f])
  have per: "\<And>s. ?P (s+?L) = ?P s" using spec unfolding row_spec_def Let_def by blast
  have count: "hits ?P 0 ?L = sum a (F \<inter> {i})" using spec unfolding row_spec_def Let_def by blast
  have pos: "0<?L" using b by simp
  have sub: "sum a (F \<inter> {i}) \<le> a i"
    by (cases "i\<in>F") (simp_all add: Int_absorb2)
  have "real (hits ?P 0 ?L) / real ?L \<le> real (a i) / real b"
    unfolding count by (rule frac_le) (use of_nat_mono[OF sub, where ?'a=real] b in auto)
  also have "\<dots> \<le> M" by (rule cap)
  finally show ?thesis by (rule periodic_rate[where P="?P" and d="?L", OF pos per, THEN iffD2])
qed

lemma price_word_free:
  assumes f: "finite F" and b: "0<b" and fresh: "i \<notin> F"
  shows "weyl_le (price_word b a F {i}) 0"
proof -
  let ?P = "price_word b a F {i}"
  let ?L = "max b (sum a F)"
  have spec: "row_spec b a {i} F ?P" by (rule price_word_correct[OF f])
  have per: "\<And>s. ?P (s+?L) = ?P s" using spec unfolding row_spec_def Let_def by blast
  have count: "hits ?P 0 ?L = sum a (F \<inter> {i})" using spec unfolding row_spec_def Let_def by blast
  have pos: "0<?L" using b by simp
  show ?thesis by (subst periodic_rate[where P="?P" and d="?L", OF pos per]) (simp add: count fresh)
qed

end

