theory Rail_Steps
  imports Rail_Words
begin

section \<open>The line assigned to a movement word\<close>

definition right_step where
  "right_step xs t a \<longleftrightarrow> t < length xs \<and> xs!t = a"

definition hop where
  "hop xs t a =
     (if right_step xs t a then Suc t
      else if 0<t \<and> right_step xs (t-1) a then t-1 else t)"

fun advance :: "turn list \<Rightarrow> nat \<Rightarrow> letter \<Rightarrow> nat" where
  "advance xs t None = t"
| "advance xs t (Some a) = hop xs t a"

lemma hop_back:
  assumes clean: "distinct_adj xs" and r: "right_step xs t a"
  shows "hop xs (Suc t) a = t"
proof -
  have "\<not> right_step xs (Suc t) a"
    using r distinct_adj_nth[OF clean, of t] by (auto simp: right_step_def)
  then show ?thesis by (simp add: hop_def r)
qed

lemma advance_back:
  assumes clean: "distinct_adj xs"
  shows "advance xs (advance xs t l) l = t"
proof (cases l)
  case None then show ?thesis by simp
next
  case (Some a)
  have "hop xs (hop xs t a) a = t"
  proof (cases "right_step xs t a")
    case True
    have "hop xs t a = Suc t" by (simp add: hop_def True)
    then show ?thesis by (simp add: hop_back[OF clean True])
  next
    case False
    then show ?thesis by (cases t) (auto simp: hop_def)
  qed
  then show ?thesis by (simp add: Some)
qed

lemma advance_upper: "advance xs t l \<le> Suc t"
  by (cases l) (auto simp: hop_def)

lemma advance_lower: "t \<le> Suc (advance xs t l)"
  by (cases l) (auto simp: hop_def)

lemma advance_closed:
  "t \<le> n \<Longrightarrow> length xs \<le> n \<Longrightarrow> advance xs t l \<le> n"
  by (cases l) (auto simp: hop_def right_step_def)

lemma spell_prefix:
  assumes le: "k \<le> length xs"
  shows "arrival (advance xs) 0 (map Some (take k xs)) = k"
  using le
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have lt: "k<length xs" using Suc.prems by simp
  then show ?case by (simp add: take_Suc_conv_app_nth Suc.IH hop_def right_step_def)
qed

lemma read_word:
  "arrival (advance (reduced w)) 0 w = length (reduced w)"
proof -
  have "arrival (advance (reduced w)) 0 w =
    arrival (advance (reduced w)) 0 (map Some (reduced w))"
    by (rule cancellation, simp, rule advance_back[OF reduced_clean])
  then show ?thesis using spell_prefix[OF le_refl, where xs="reduced w"] by simp
qed

lemma crossing:
  assumes a: "t\<le>k" and b: "k < arrival (advance xs) t w"
  shows "\<exists>u j v. w = u @ Some j # v \<and> arrival (advance xs) t u = k"
  using a b
proof (induction w arbitrary: t)
  case Nil then show ?case by simp
next
  case (Cons l w)
  show ?case
  proof (cases "k < advance xs t l")
    case True
    then have "k=t" using Cons.prems(1) advance_upper[of xs t l] by simp
    moreover obtain j where "l = Some j" using True Cons.prems(1) by (cases l) auto
    ultimately show ?thesis by (intro exI[of _ "[]"] exI[of _ j] exI[of _ w]) simp
  next
    case False
    then obtain u j v where a: "w = u @ Some j # v" "arrival (advance xs) (advance xs t l) u = k"
      using Cons.IH[of "advance xs t l"] Cons.prems(2) by auto
    show ?thesis by (intro exI[of _ "l#u"] exI[of _ j] exI[of _ v]) (simp add: a)
  qed
qed

end
