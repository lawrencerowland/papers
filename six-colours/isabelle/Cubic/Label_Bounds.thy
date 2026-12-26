theory Label_Bounds
  imports Rejection_Cost
begin

section \<open>Two ways to bound one path\<close>

primrec arrival :: "('s \<Rightarrow> 'l \<Rightarrow> 's) \<Rightarrow> 's \<Rightarrow> 'l list \<Rightarrow> 's" where
  "arrival T s [] = s"
| "arrival T s (a#w) = arrival T (T s a) w"

context instructions
begin

lemma arrival_bij: "bij (\<lambda>s. arrival T s w)"
proof (induction w)
  case Nil then show ?case by (simp add: bij_def inj_on_def)
next
  case (Cons a w)
  show ?case using bij_comp[OF bij_step[of a] Cons.IH] by (simp add: o_def)
qed

lemma arrival_inv:
  "inv (\<lambda>t. arrival T t w) (arrival T s w) = s"
  by (rule inv_f_f[OF bij_is_inj[OF arrival_bij]])

end

lemma overrun_exp:
  "exp (2 * r s) * exp (2 * (overrun T r d (T s a) w + real (length w)*d))
    \<le> exp (2 * (overrun T r d s (a#w) + real (length (a#w))*d))"
  by (simp only: exp_add[symmetric] exp_le_cancel_iff overrun.simps length_Cons of_nat_Suc distrib_right mult_1_left)
     (auto simp: max_def)

context reflecting
begin

lemma local_cost:
  "kernel s a \<le> q a * exp (2 * reject s)"
  "p s * kernel s a \<le> p (T s a) * (q a * exp (2 * reject s))"
proof -
  have base: "q a \<le> q a * exp (2 * reject s)"
    by (subst mult_1_right[symmetric, of "q a"], rule mult_left_mono) (simp_all add: reject_nn q_nn)
  have hold_bound: "kernel s hold \<le> q hold * exp (2 * reject s)"
  proof -
    have "reject s \<le> q hold * (2 * reject s)" using reject_nn[of s] lazy by (insert mult_right_mono[OF lazy reject_nn, of s], linarith)
    then have "kernel s hold \<le> q hold * (1 + 2 * reject s)"
      using ac_bound(2)[of s hold] by (simp add: kernel_def distrib_left)
    also have "\<dots> \<le> q hold * exp (2 * reject s)"
      by (intro mult_left_mono q_nn exp_ge_add_one_self)
    finally show ?thesis .
  qed
  show "kernel s a \<le> q a * exp (2 * reject s)"
    by (cases "a=hold") (use hold_bound ac_bound(2)[of s a] base in \<open>auto simp: kernel_def\<close>)
  show "p s * kernel s a \<le> p (T s a) * (q a * exp (2 * reject s))"
  proof (cases "a=hold")
    case True then show ?thesis
      by (simp only: rest, intro mult_left_mono hold_bound pos)
  next
    case False
    then have "p s * kernel s a = q a * min (p s) (p (T s a))"
      by (simp add: kernel_def ac_weight)
    also have "\<dots> \<le> q a * p (T s a)" by (intro mult_left_mono q_nn min.cobounded2)
    also have "\<dots> \<le> p (T s a) * (q a * exp (2 * reject s))"
      using mult_left_mono[OF base pos, of "T s a"] by (simp add: mult.commute)
    finally show ?thesis .
  qed
qed

end

end
