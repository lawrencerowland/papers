theory Escape
  imports Tickets
begin

section \<open>Exponential escape of the reduced word\<close>

definition potential :: "turn list \<Rightarrow> real" where
  "potential s = (3/4)^length s"

lemma one_step:
  "(\<Sum>l\<in>(UNIV::'a::finite ticket set). ticket_mass l * potential (push_turn s (command l)))
    \<le> 35/36 * potential s"
proof -
  have e: "(\<Sum>l\<in>(UNIV::'a ticket set). ticket_mass l * potential (push_turn s (command l))) =
      1/2 * potential s + 1/6 * (\<Sum>j\<in>UNIV. potential (push_turn s (Some j)))"
    using ticket_average[where f="\<lambda>a. potential (push_turn s a)" and 'a='a] by simp
  show ?thesis
  proof (cases s)
    case Nil show ?thesis by (subst e, simp add: Nil sum_turn potential_def)
  next
    case (Cons b bs)
    have "b=None \<or> b=Some False \<or> b=Some True" by (cases b) auto
    then show ?thesis by (subst e, auto simp: sum_turn Cons potential_def power_Suc)
  qed
qed

lemma potential_estimate:
  "(\<Sum>w\<in>(wordsN n::'a::finite ticket list set).
     iidW ticket_mass w * potential (arrival push_turn s (map command w))) \<le>
      (35/36)^n * potential s"
proof (induction n arbitrary: s)
  case 0 show ?case by simp
next
  case (Suc n)
  let ?W = "wordsN n::'a ticket list set"
  let ?Q = "iidW ticket_mass :: 'a ticket list \<Rightarrow> real"
  let ?P = "\<lambda>s w. potential (arrival push_turn s (map command w))"
  have "(\<Sum>w\<in>(wordsN (Suc n)::'a ticket list set). ?Q w * ?P s w) =
    (\<Sum>a\<in>(UNIV::'a ticket set). ticket_mass a * (\<Sum>v\<in>?W. ?Q v * ?P (push_turn s (command a)) v))"
    by (simp only: sum_words_Suc sum_distrib_left iidW_simps list.map arrival.simps mult.assoc)
  also have "\<dots> \<le> (\<Sum>a\<in>(UNIV::'a ticket set). ticket_mass a * ((35/36)^n * potential (push_turn s (command a))))"
    by (intro sum_mono mult_left_mono Suc.IH ticket_nonneg)
  also have "\<dots> = (35/36)^n * (\<Sum>a\<in>(UNIV::'a ticket set). ticket_mass a * potential (push_turn s (command a)))"
    by (simp only: sum_distrib_left sum_distrib_right ac_simps)
  also have "\<dots> \<le> (35/36)^n * (35/36 * potential s)"
    by (intro mult_left_mono one_step) simp
  also have "\<dots> = (35/36)^Suc n * potential s" by (simp add: ac_simps)
  finally show ?case .
qed

end
