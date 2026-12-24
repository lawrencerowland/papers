theory One_Branch
  imports Price_Tables
begin

section \<open>One branch yields a bijection at the required distortion\<close>

definition chosen :: "ticket \<Rightarrow> nat \<Rightarrow> place" where
  "chosen z n = (map z [0..<n],0)"

lemma chosen_in: "z\<in>F \<Longrightarrow> chosen z n \<in> places F n"
  by (auto simp: chosen_def places_def)

lemma chosen_at [simp]: "decode n (chosen z n) = front n z"
  by (simp add: chosen_def decode_front)

lemma pay_chosen [simp]: "tariff n (chosen z n) = rate n z"
  by (simp add: tariff_def rate_def)

lemma node_chosen:
  assumes u: "finite U" and v: "finite V"
  shows "consistent_at n (changes U {chosen z n}) (changes V {chosen z (Suc n)}) t =
         consistent_at n U V t"
  unfolding consistent_at_def delta_parity[OF u] delta_parity[OF v] by auto

lemma cut_chosen [simp]:
  "crosses_cut n C (chosen z n) =
    ((front n (source z) \<in> C) \<noteq> (front n (target z) \<in> C))"
  by (simp add: crosses_cut_def)

lemma meter_change:
  assumes u: "finite U" and v: "finite V" and r: "rate n z \<le> t"
      and k: "0<k" and inv: "1/real k \<le> t"
  shows "abs (meter k (source z) n U V i -
        meter k (target z) n (changes U {chosen z n}) (changes V {chosen z (Suc n)}) i) \<le> t"
proof (cases i rule: dial_cases)
  case 1
  show ?thesis unfolding 1 meter.simps by (rule order_trans[OF delta_count[OF u k] inv])
next
  case 2
  show ?thesis unfolding 2 meter.simps
    by (rule truncate_one, subst delta_sum[OF u tariff_nn]) (simp add: r)
next
  case (3 L)
  have "0 \<le> t" by (rule order_trans[OF _ inv]) simp
  then show ?thesis by (simp add: 3 node_chosen[OF u v])
next
  case (4 C)
  have nn: "0\<le>t" by (rule order_trans[OF _ inv]) simp
  have eq: "(parity_of (changes U {chosen z n}) (crosses_cut n D) \<noteq> (front n (target z) \<in> D)) =
            (parity_of U (crosses_cut n D) \<noteq> (front n (source z) \<in> D))" for D
    by (simp only: delta_parity[OF u] cut_chosen, blast)
  show ?thesis by (simp only: 4 meter.simps eq) (simp add: nn)
qed

lemma moving_labels:
  assumes z: "z\<in>F" and price: "\<And>n. rate n z \<le> t" and k: "0<k" and inv: "1/real k \<le> t"
  shows "abs (report F k (source z) xs i -
        report F k (target z) (modify (\<lambda>n. toggle (chosen z n)) xs) i) \<le> t"
proof (cases "length xs < 2")
  case True
  have "0\<le>t" by (rule order_trans[OF _ inv]) simp
  with True show ?thesis by (simp add: report_def)
next
  case False
  let ?n = "length xs - 2"
  have l: "length xs = ?n+2" using False by simp
  have m: "length (modify (\<lambda>n. toggle (chosen z n)) xs) = ?n+2" using l by simp
  have a: "?n < length xs" and b: "Suc ?n < length xs" using False by auto
  show ?thesis unfolding report_at[OF m] report_at[OF l] nth_modify[OF a] nth_modify[OF b]
         add_entry[OF chosen_in[OF z]]
    by (rule meter_change[OF fin_entries fin_entries price k inv])
qed

definition lifted :: "nat \<Rightarrow> (vertex \<Rightarrow> vertex \<Rightarrow> real) \<Rightarrow> vertex \<Rightarrow> vertex \<Rightarrow> real" where
  "lifted k d x y = (if x=y then 0 else max (1/real k) (d x y))"

abbreviation space_table :: "ticket set \<Rightarrow> nat \<Rightarrow> vertex \<Rightarrow> packet room \<Rightarrow> packet room \<Rightarrow> real" where
  "space_table F k x \<equiv> table (report F k x)"

theorem bijection_hit:
  assumes P: "presents d F" and k: "0<k"
  obtains f where "\<And>u. f (f u) = u"
    "close_table (report F k x) (report F k y) f (lifted k d x y)"
proof (cases "x=y")
  case True
  show ?thesis by (rule that[of id]) (simp_all add: lifted_def close_table_def True)
next
  case False
  obtain z where good: "z\<in>F" and x: "source z=x" and y: "target z=y" and r: "quotes z (d x y)"
    using P unfolding presents_def by blast
  let ?A = "\<lambda>n. toggle (chosen z n)"
  interpret T: toggles ?A by standard simp
  have nn: "0 \<le> lifted k d x y" by (simp add: lifted_def le_max_iff_disj)
  have pr: "rate n z \<le> lifted k d x y" for n
    using r False by (auto simp: quotes_def lifted_def intro: max.coboundedI2)
  have base: "1/real k \<le> lifted k d x y" using False by (simp add: lifted_def le_max_iff_disj)
  have cmp: "close_table (report F k x) (report F k y) T.extend (lifted k d x y)"
    by (rule T.good_table[OF nn], rule moving_labels[OF good pr k base, unfolded x y])
  show ?thesis by (rule that[OF T.extend_inverse cmp])
qed

theorem admission_hit:
  assumes P: "presents d F" and k: "0<k"
  shows "admission (space_table F k x) (space_table F k y) (lifted k d x y)"
proof -
  obtain f where inv: "\<And>u. f (f u) = u"
      and cost: "close_table (report F k x) (report F k y) f (lifted k d x y)"
    by (rule bijection_hit[where x=x and y=y, OF P k]) (rule that, assumption+)
  show ?thesis by (rule table_admission[OF cost _ inv]) (simp add: lifted_def le_max_iff_disj)
qed
end

