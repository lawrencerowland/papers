theory Moved_Sequence
  imports Isolated_Levels
begin

section \<open>Moving successive representatives in a complete metric\<close>

definition step_limit :: "nat \<Rightarrow> real" where
  "step_limit n = (1/2)^n"

lemma step_pos: "0 < step_limit n" by (simp add: step_limit_def)

lemma small_steps:
  assumes t: "0 < t"
  shows "\<exists>N. \<forall>m\<ge>N. 2*step_limit m < t"
proof -
  have a: "abs ((1/2)::real) < 1" by simp
  have b: "0<t/2" using t by simp
  obtain N where "\<forall>m\<ge>N. abs (((1/2)::real)^m)<t/2"
    using Archimedean_eventually_pow_inverse[OF a b] unfolding eventually_sequentially by blast
  then show ?thesis by (intro exI[of _ N] allI impI) (simp add: step_limit_def field_simps)
qed

definition tends_h :: "('a \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "tends_h h a z \<longleftrightarrow> (\<forall>t>0. \<exists>N. \<forall>i\<ge>N. h (a i) z < t)"

locale movable =
  fixes h s :: "'a \<Rightarrow> 'a \<Rightarrow> real"
  assumes hself: "h x x = 0"
    and hswap: "h x y = h y x"
    and hchain: "h x z \<le> h x y + h y z"
    and complete_h: "\<And>a. (\<And>t. 0<t \<Longrightarrow> \<exists>N. \<forall>i\<ge>N. \<forall>j\<ge>N. h (a i) (a j) < t)
            \<Longrightarrow> \<exists>z. tends_h h a z"
    and sself: "s x x = 0"
    and snn: "0 \<le> s x y"
    and sswap: "s x y = s y x"
    and schain: "s x z \<le> s x y + s y z"
    and cheaper: "s x y \<le> h x y"
    and move: "s x y < t \<Longrightarrow> \<exists>v. s y v = 0 \<and> h x v < t"
begin

lemma telescope:
  assumes steps: "\<And>n. h (a n) (a (Suc n)) < step_limit n" and le: "m \<le> n"
  shows "h (a m) (a n) \<le> 2*step_limit m - 2*step_limit n"
  using le
proof (induction n rule: nat_induct_at_least)
  case base
  then show ?case by (simp add: hself)
next
  case (Suc i)
  have eq: "2*step_limit (Suc i) = step_limit i" by (simp add: step_limit_def power_Suc)
  show ?case using hchain[of "a m" "a (Suc i)" "a i"] steps[of i] Suc.IH eq by linarith
qed

lemma fast_converges:
  assumes steps: "\<And>n. h (a n) (a (Suc n)) < step_limit n"
  shows "\<exists>z. tends_h h a z"
proof (rule complete_h)
  fix t :: real assume "0<t"
  then obtain N where n: "\<And>m. m\<ge>N \<Longrightarrow> 2*step_limit m<t" using small_steps by blast
  have b: "h (a i) (a j) < t" if "i\<ge>N" "i\<le>j" for i j
    using n[OF that(1)] telescope[OF steps that(2)] step_pos[of j] by linarith
  show "\<exists>N. \<forall>i\<ge>N. \<forall>j\<ge>N. h (a i) (a j)<t" by (rule exI[of _ N]) (metis b hswap linear)
qed

lemma choose_moves:
  assumes speed: "\<And>n. s (u n) (u (Suc n)) < step_limit n"
  obtains a where "\<And>n. s (u n) (a n) = 0" "\<And>n. h (a n) (a (Suc n)) < step_limit n"
proof -
  let ?v = "\<lambda>n x. SOME y. s (u (Suc n)) y=0 \<and> h x y < step_limit n"
  define a where "a = rec_nat (u 0) ?v"
  have start: "a 0=u 0" and step: "\<And>n. a (Suc n)=?v n (a n)" by (simp_all add: a_def)
  have v: "s (u (Suc n)) (a (Suc n))=0 \<and> h (a n) (a (Suc n)) < step_limit n"
    if "s (u n) (a n)=0" for n
  proof -
    have lt: "s (a n) (u (Suc n)) < step_limit n"
      using schain[of "a n" "u (Suc n)" "u n"] sswap[of "a n" "u n"] that speed[of n] by linarith
    show ?thesis unfolding step[of n] by (rule someI_ex[OF move[OF lt]])
  qed
  have zero: "s (u n) (a n)=0" for n by (induction n) (simp add: start sself, meson v)
  show thesis by (rule that[OF zero]) (use zero v in blast)
qed

theorem moved_limit:
  assumes speed: "\<And>n. s (u n) (u (Suc n)) < step_limit n"
  shows "\<exists>z. tends_h s u z"
proof -
  obtain a where aa: "\<And>n. s (u n) (a n) = 0" "\<And>n. h (a n) (a (Suc n)) < step_limit n"
    by (rule choose_moves[OF speed]) (rule that, assumption+)
  obtain z where lim: "tends_h h a z" using fast_converges[OF aa(2)] by blast
  have b: "s (u i) z \<le> h (a i) z" for i
    using aa(1)[of i] schain[of "u i" z "a i"] cheaper[of "a i" z] by linarith
  show ?thesis by (rule exI[of _ z]) (use lim b in \<open>unfold tends_h_def, meson le_less_trans\<close>)
qed
end
end
