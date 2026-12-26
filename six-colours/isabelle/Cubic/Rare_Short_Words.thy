theory Rare_Short_Words
  imports Movement_Strings
begin

definition decay :: real where "decay = 99/100"
lemma decay_range: "0\<le>decay" "decay<1" "3/4 \<le> decay" "2/3 \<le> decay"
  by (simp_all add: decay_def)

lemma iid_prefix:
  assumes norm: "(\<Sum>l\<in>UNIV. q l) = 1" and le: "m\<le>n"
  shows "(\<Sum>w\<in>wordsN n. iidW q w * F (take m w)) = (\<Sum>v\<in>wordsN m. iidW q v * F v)"
  using walkE_prefix[where K="\<lambda>_. q" and s="()" and T="\<lambda>_ _. ()" and F=F, OF norm le]
  by (simp add: walkE_def constant_path)

lemma rare_short_words:
  "(\<Sum>w\<in>(wordsN (Suc n)::'a::finite script set). Q w *
       (if slow i n (trajectory w) then 1 else 0)) \<le> decay^n"
proof -
  let ?W = "wordsN (Suc n)::'a script set"
  let ?A = "wordsN (Suc n)::'a ticket list set"
  let ?B = "wordsN n::'a ticket list set"
  let ?P = "\<lambda>v. potential (arrival push_turn [] (map command v))"
  let ?T = "\<lambda>w. ?P (take n (component i w))"
  have pt: "(if slow i n (trajectory w) then 1 else 0) \<le> (100/99)^n * ?T w" for w::"'a script"
  proof (cases "slow i n (trajectory w)")
    case True
    then have lt: "length (arrival push_turn [] (map command (take n (component i w)))) < cells n"
      by (simp add: slow_def take_map reduced_def)
    show ?thesis using short_length[OF lt] by (simp add: potential_def True)
  next
    case False then show ?thesis by (simp add: potential_def)
  qed
  have "(\<Sum>w\<in>?W. Q w * (if slow i n (trajectory w) then 1 else 0)) \<le>
      (\<Sum>w\<in>?W. Q w * ((100/99)^n * ?T w))"
    by (intro sum_mono mult_left_mono Q_nn pt)
  also have "\<dots> = (100/99)^n * (\<Sum>w\<in>?W. Q w * ?T w)"
    by (simp only: sum_distrib_left sum_distrib_right ac_simps)
  also have "\<dots> = (100/99)^n * (\<Sum>v\<in>?A. iidW ticket_mass v * ?P (take n v))"
    by (subst marginal_iid[where i=i and F="\<lambda>v. ?P (take n v)", OF ticket_one]) (rule refl)
  also have "\<dots> = (100/99)^n * (\<Sum>v\<in>?B. iidW ticket_mass v * ?P v)"
    by (subst iid_prefix[where F="?P", OF ticket_one le_SucI[OF le_refl]]) (rule refl)
  also have "\<dots> \<le> (100/99)^n * ((35/36)^n * potential [])"
    by (intro mult_left_mono potential_estimate) simp
  also have "\<dots> = ((100/99)*(35/36))^n"
    by (simp only: power_mult_distrib potential_def list.size power_0 mult_1_right)
  also have "\<dots> \<le> decay^n" by (intro power_mono) (simp_all add: decay_def)
  finally show ?thesis .
qed

end
