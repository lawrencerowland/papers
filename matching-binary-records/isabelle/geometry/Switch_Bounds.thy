theory Switch_Bounds
  imports Finite_Switches Correspondence_Value
begin

section \<open>Readings change by at most the price of the added or removed input\<close>

lemma delta_sum:
  fixes w :: "'a \<Rightarrow> real"
  assumes fin: "finite U" and nn: "0 \<le> w i"
  shows "abs (sum w U - sum w (changes U {i})) = w i"
proof (cases "i\<in>U")
  case True
  have eq: "changes U {i} = U-{i}" using True by auto
  have "sum w U = w i + sum w (U-{i})" by (rule sum.remove[OF fin True])
  then show ?thesis unfolding eq using nn by linarith
next
  case False
  have eq: "changes U {i} = insert i U" using False by auto
  show ?thesis by (simp add: eq fin False nn)
qed

lemma truncate_one:
  fixes x y t::real
  assumes e: "abs (x - y) \<le> t"
  shows "abs (min 1 x - min 1 y) \<le> t"
  using e by (cases "1 \<le> x"; cases "1 \<le> y"; simp only: min_def; auto; linarith)

lemma delta_count:
  assumes f: "finite U" and k: "0<k"
  shows "abs (min 1 (real (card U)/real k) -
         min 1 (real (card (changes U {i}))/real k)) \<le> 1 / real k"
proof (rule truncate_one)
  have nonneg: "0 \<le> 1/real k" by simp
  have "abs (sum (\<lambda>_. 1/real k) U - sum (\<lambda>_. 1/real k) (changes U {i})) = 1/real k"
    by (rule delta_sum[OF f nonneg])
  then show "abs (real (card U)/real k - real (card (changes U {i}))/real k) \<le> 1/real k"
    by simp
qed

definition parity_of :: "'a set \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool" where
  "parity_of A P = odd (card {i\<in>A. P i})"

lemma delta_parity:
  assumes f: "finite U"
  shows "parity_of (changes U {i}) P = (parity_of U P \<noteq> P i)"
  unfolding parity_of_def changes_filter by (subst parity_changes) (use f in simp, simp, simp only: single_odd)

end
