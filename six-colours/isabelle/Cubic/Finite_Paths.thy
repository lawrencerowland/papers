theory Finite_Paths
  imports Complex_Main "HOL-Library.FuncSet"
begin

section \<open>Finite strings and products\<close>

definition wordsN :: "nat \<Rightarrow> 'a list set" where
  "wordsN n = {xs. length xs = n}"

lemma in_wordsN [simp]: "xs \<in> wordsN n \<longleftrightarrow> length xs = n"
  by (simp add: wordsN_def)

lemma wordsN_zero [simp]: "wordsN 0 = {[]}"
  by (auto simp: wordsN_def)

lemma wordsN_finite [simp]: "finite (wordsN n :: 'a::finite list set)"
  using finite_lists_length_eq[of "UNIV :: 'a set" n] by (simp add: wordsN_def)

lemma wordsN_card [simp]: "card (wordsN n :: 'a::finite list set) = card (UNIV :: 'a set)^n"
  using card_lists_length_eq[of "UNIV :: 'a set" n] by (simp add: wordsN_def)

lemma sum_words_Suc:
  fixes f :: "'a list \<Rightarrow> 'b::comm_monoid_add"
  shows "(\<Sum>w\<in>wordsN (Suc n). f w) = (\<Sum>a\<in>UNIV. \<Sum>w\<in>wordsN n. f (a#w))"
proof -
  have eq: "(wordsN (Suc n) :: 'a list set) =
    (\<lambda>(w,a). a#w) ` (wordsN n \<times> UNIV)" for n
    using lists_length_Suc_eq[where A="UNIV :: 'a set" and n=n] by (simp add: wordsN_def)
  show ?thesis
    by (subst eq, subst sum.reindex[OF inj_split_Cons])
       (simp only: sum.cartesian_product' o_apply prod.case, rule sum.swap)
qed

lemma independent_product_sum:
  fixes f :: "'a::finite \<Rightarrow> 'b::finite \<Rightarrow> real"
  shows "(\<Sum>l\<in>UNIV. \<Prod>i\<in>UNIV. f i (l i)) = (\<Prod>i\<in>UNIV. \<Sum>a\<in>UNIV. f i a)"
proof -
  have "PiE (UNIV::'a set) (\<lambda>_. UNIV::'b set) = UNIV"
    by (auto simp: PiE_def Pi_def extensional_def)
  then show ?thesis by (simp add: prod_sum_PiE)
qed

lemma independent_product_marginal:
  fixes f :: "'a::finite \<Rightarrow> 'b::finite \<Rightarrow> real"
  assumes total: "\<And>i. (\<Sum>a\<in>UNIV. f i a) = 1"
  shows "(\<Sum>l\<in>UNIV. (\<Prod>j\<in>UNIV. f j (l j)) * F (l i)) = (\<Sum>a\<in>UNIV. f i a * F a)"
proof -
  define g where "g j a = (if j=i then f j a * F a else f j a)" for j a
  have split: "(\<Prod>j\<in>UNIV. f j (l j)) * F (l i) = (\<Prod>j\<in>UNIV. g j (l j))" for l
  proof -
    have eq: "(\<Prod>j\<in>UNIV-{i}. f j (l j)) = (\<Prod>j\<in>UNIV-{i}. g j (l j))"
      by (rule prod.cong) (auto simp: g_def)
    have gi: "g i (l i) = f i (l i) * F (l i)" by (simp add: g_def)
    show ?thesis
      by (subst prod.remove[OF finite UNIV_I, where x=i],
          subst prod.remove[OF finite UNIV_I, where x=i])
         (simp only: eq gi mult.assoc mult.left_commute mult.commute)
  qed
  have rest: "(\<Prod>j\<in>UNIV-{i}. \<Sum>a\<in>UNIV. g j a) = 1"
    by (rule prod.neutral) (simp add: g_def total)
  show ?thesis
    by (simp only: split independent_product_sum,
        subst prod.remove[OF finite UNIV_I, where x=i])
       (simp only: rest mult_1_right, simp add: g_def)
qed

end
