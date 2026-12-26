theory Path_Laws
  imports Finite_Paths
begin

section \<open>Weights of finite paths\<close>

primrec weight :: "('s \<Rightarrow> 'l \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'l \<Rightarrow> real) \<Rightarrow> 's \<Rightarrow> 'l list \<Rightarrow> real" where
  "weight T K s [] = 1"
| "weight T K s (a#w) = K s a * weight T K (T s a) w"

definition walkE :: "('s \<Rightarrow> 'l \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'l \<Rightarrow> real) \<Rightarrow> 's \<Rightarrow> nat \<Rightarrow> ('l list \<Rightarrow> real) \<Rightarrow> real" where
  "walkE T K s n F = (\<Sum>w\<in>wordsN n. weight T K s w * F w)"

lemma walkE_zero [simp]: "walkE T K s 0 F = F []"
  by (simp add: walkE_def)

lemma walkE_Suc: "walkE T K s (Suc n) F =
    (\<Sum>a\<in>UNIV. K s a * walkE T K (T s a) n (\<lambda>w. F (a#w)))"
  by (simp only: walkE_def sum_words_Suc weight.simps mult.assoc sum_distrib_left)

lemma walkE_plus: "walkE T K s n (\<lambda>w. F w + G w) = walkE T K s n F + walkE T K s n G"
  by (simp add: walkE_def distrib_left sum.distrib)

lemma walkE_scale: "walkE T K s n (\<lambda>w. c * F w) = c * walkE T K s n F"
  by (simp add: walkE_def sum_distrib_left ac_simps)

lemma walkE_sum: "walkE T K s n (\<lambda>w. \<Sum>i\<in>I. F i w) = (\<Sum>i\<in>I. walkE T K s n (F i))"
  by (simp only: walkE_def sum_distrib_left, rule sum.swap)

lemma weight_pos: "(\<And>s a. 0\<le>K s a) \<Longrightarrow> 0 \<le> weight T K s w"
  by (induction w arbitrary: s) (auto intro!: mult_nonneg_nonneg)

lemma walkE_mono:
  assumes pos: "\<And>s a. 0 \<le> K s a" and pts: "\<And>w. length w = n \<Longrightarrow> F w \<le> G w"
  shows "walkE T K s n F \<le> walkE T K s n G"
  unfolding walkE_def by (intro sum_mono mult_left_mono weight_pos[OF pos]) (auto intro: pts)

lemma walkE_const:
  assumes norm: "\<And>s. (\<Sum>a\<in>UNIV. K s a) = 1"
  shows "walkE T K s n (\<lambda>_. c) = c"
proof (induction n arbitrary: s)
  case 0 then show ?case by simp
next
  case (Suc n)
  then show ?case by (simp only: walkE_Suc Suc.IH sum_distrib_right[symmetric] norm mult_1_left)
qed

lemma walkE_prefix:
  assumes norm: "\<And>s. (\<Sum>a\<in>UNIV. K s a) = 1" and le: "m\<le>n"
  shows "walkE T K s n (\<lambda>w. F (take m w)) = walkE T K s m F"
  using le
proof (induction m arbitrary: n s F)
  case 0 then show ?case by (simp add: walkE_const[OF norm])
next
  case (Suc m)
  then obtain r where n: "n=Suc r" and le: "m \<le> r" by (cases n) auto
  have e: "walkE T K (T s a) r (\<lambda>w. F (a # take m w)) =
      walkE T K (T s a) m (\<lambda>w. F (a # w))" for a
    by (rule Suc.IH[where F="\<lambda>w. F (a#w)", OF le])
  show ?case by (simp only: n walkE_Suc take_Suc_Cons e)
qed

end
