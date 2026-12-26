theory Addressing
  imports Tree_Obstruction
begin

section \<open>Putting each digit into a square\<close>

definition square_digit :: "digit \<Rightarrow> nat\<times>nat" where
  "square_digit = (SOME f. bij_betw f UNIV ({..<1024} \<times> {..<1024}))"

lemma digit_bij:
  "bij_betw square_digit UNIV ({..<1024} \<times> {..<1024})"
  unfolding square_digit_def
  by (rule someI_ex[where P="\<lambda>f::digit\<Rightarrow>nat\<times>nat. bij_betw f UNIV ({..<1024} \<times> {..<1024})"],
      rule finite_same_card_bij) (simp_all add: card_digit card_cartesian_product degreeN_def)

definition key :: "bool \<Rightarrow> digit \<Rightarrow> nat" where
  "key b d = (if b then snd (square_digit d) else fst (square_digit d))"

lemma key_bound: "key b d < 1024"
  using bspec[OF bij_betwE[OF digit_bij] UNIV_I, of d]
  by (cases "square_digit d") (auto simp: key_def)

lemma same_digit:
  assumes "\<And>b. key b d = key b e"
  shows "d=e"
  by (rule injD[OF bij_betw_imp_inj_on[OF digit_bij]], rule prod_eqI)
     (use assms[of True] assms[of False] in \<open>simp_all add: key_def\<close>)

definition address :: "bool \<Rightarrow> node \<Rightarrow> nat" where
  "address b u = arrival (\<lambda>x d. 1024*x + key b d) 0 u"

lemma address_simps [simp]:
  "address b [] = 0"
  "address b (u@[d]) = 1024*address b u + key b d"
  by (simp_all add: address_def)

lemma address_range: "address b u < 1024 ^ length u"
proof (induction u rule: rev_induct)
  case Nil show ?case by simp
next
  case (snoc d u)
  have "1024 * address b u + key b d < 1024 * 1024 ^ length u"
    using snoc.IH key_bound[of b d] by linarith
  then show ?case by (simp add: mult.commute)
qed

lemma address_inj:
  assumes l: "length u=length v" and a: "\<And>b. address b u = address b v"
  shows "u=v"
  using l a
proof (induction u arbitrary: v rule: rev_induct)
  case Nil then show ?case by simp
next
  case (snoc d u)
  then obtain w e where w: "v=w@[e]" by (cases v rule: rev_cases) auto
  have eq: "1024*address b u + key b d = 1024*address b w + key b e" for b
    using snoc.prems(2)[of b] by (simp add: w)
  have a: "address b u=address b w" for b
    using eq[of b] key_bound[of b d] key_bound[of b e] by linarith
  have "d=e" by (rule same_digit) (use eq in \<open>simp add: a\<close>)
  moreover have "u=w" by (rule snoc.IH[OF _ a]) (use snoc.prems(1) w in auto)
  ultimately show ?case by (simp add: w)
qed

end
