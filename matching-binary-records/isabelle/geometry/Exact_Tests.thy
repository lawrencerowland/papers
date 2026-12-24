theory Exact_Tests
  imports Recovered_Path
begin

section \<open>The countable binary readings enforce every parity and endpoint test\<close>

context matched_path
begin

lemma node_read:
  "\<not> consistent_at n (D n) (D (Suc n)) (decode n (L,0))"
proof -
  have eq: "consistent_at n {} {} (decode n (L,0)) =
      consistent_at n (D n) (D (Suc n)) (decode n (L,0))"
    by (rule exact_bits) (use inspects[of n "node_dial L"] in \<open>simp only: meter.simps\<close>)
  have no: "\<not>consistent_at n {} {} (decode n (L,0))"
    by (simp add: consistent_at_def parity_of_def)
  then show ?thesis using eq by blast
qed

lemma all_nodes: "\<not>consistent_at n (D n) (D (Suc n)) a"
proof (cases "a \<in> front n ` F")
  case True
  then obtain z where "a = front n z" by auto
  then show ?thesis using node_read[of n "map z [0..<n]"] by (simp add: decode_front)
next
  case False
  have projection: "front n (decode (Suc n) j) \<in> front n ` F" if j0: "j\<in>D (Suc n)" for j
  proof -
    obtain z where "decode (Suc n) j = front (Suc n) z" "z\<in>F"
      using valid_node[OF j0] by auto
    then show ?thesis by simp
  qed
  have one: "{i\<in>D n. decode n i=a} = {}" using False valid_node by auto
  have two: "{i\<in>D (Suc n). front n (decode (Suc n) i)=a} = {}" using False projection by auto
  show ?thesis unfolding consistent_at_def parity_of_def one two by simp
qed

lemma nodes:
  "odd (card {i\<in>D n. decode n i=a}) =
     odd (card {j\<in>D (Suc n). front n (decode (Suc n) j)=a})"
  using all_nodes[of n a] by (simp add: consistent_at_def parity_of_def)

lemma cut_read:
  "parity_of (D n) (crosses_cut n (cut_set n L)) =
   ((front n x \<in> cut_set n L) \<noteq> (front n y \<in> cut_set n L))"
proof -
  have eq: "(parity_of {} (crosses_cut n (cut_set n L)) \<noteq> (front n x \<in> cut_set n L)) =
     (parity_of (D n) (crosses_cut n (cut_set n L)) \<noteq> (front n y \<in> cut_set n L))"
    by (rule exact_bits) (use inspects[of n "cut_dial L"] in \<open>simp only: meter.simps\<close>)
  have empty: "\<not>parity_of {} (crosses_cut n (cut_set n L))" by (simp add: parity_of_def)
  show ?thesis using eq empty by blast
qed

lemma all_cuts:
  "parity_of (D n) (crosses_cut n C) = ((front n x \<in> C) \<noteq> (front n y \<in> C))"
proof -
  obtain L where c: "\<And>u. (front n u \<in> cut_set n L) = (front n u \<in> C)"
    by (rule finite_labels[where C=C and n=n]) (rule that, assumption)
  show ?thesis using cut_read[of n L] unfolding crosses_cut_def by (simp only: c)
qed

lemma endpoints:
  "ends_at (D n) ((\<lambda>a. front n (source a)) \<circ> decode n)
   ((\<lambda>a. front n (target a)) \<circ> decode n) (front n x) (front n y)"
  using all_cuts[of n] unfolding ends_at_def crosses_def parity_of_def crosses_cut_def
  by (simp only: comp_apply; blast)

lemma triggered:
  assumes diff: "x\<noteq>y"
  shows "1/real k \<le> t"
proof -
  obtain n where n: "front n x \<noteq> front n y"
    using prefix_separates[OF diff] by (meson eventually_happens sequentially_bot)
  have odd: "parity_of (D n) (crosses_cut n {front n x})"
    using all_cuts[of n "{front n x}"] n by auto
  have "D n \<noteq> {}" using odd by (auto simp: parity_of_def)
  then have c: "1 \<le> real (card (D n))" using fin[of n] by (simp add: card_gt_0_iff Suc_le_eq)
  show ?thesis by (rule order_trans[OF divide_right_mono[OF c] bound_count]) simp
qed

end
end
