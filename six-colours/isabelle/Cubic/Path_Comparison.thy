theory Path_Comparison
  imports Label_Bounds
begin

section \<open>A common initial state and one selected endpoint\<close>

context reflecting
begin

lemma path_cost:
  assumes nn: "\<And>s. 0 \<le> m s" and x: "\<And>s a. m s * kernel s a \<le> m (T s a) * (q a * exp (2 * reject s))"
  shows "m s * weight T kernel s w \<le> m (arrival T s w) *
    (iidW q w * exp (2 * (overrun T reject d s w + real (length w)*d)))"
proof (induction w arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons a w)
  let ?t = "T s a"
  let ?L = "\<lambda>s w. exp (2 * (overrun T reject d s w + real (length w)*d))"
  have b: "0 \<le> q a * exp (2 * reject s)" using q_nn by (intro mult_nonneg_nonneg) simp_all
  have "m s * weight T kernel s (a#w) =
      m s * kernel s a * weight T kernel ?t w" by (simp add: mult.assoc)
  also have "\<dots> \<le> m ?t * (q a * exp (2 * reject s)) * weight T kernel ?t w"
    by (intro mult_right_mono x weight_pos kernel_nn)
  also have "\<dots> = (q a * exp (2 * reject s)) * (m ?t * weight T kernel ?t w)"
    by (simp add: ac_simps)
  also have "\<dots> \<le> (q a * exp (2 * reject s)) * (m (arrival T ?t w) * (iidW q w * ?L ?t w))"
    by (rule mult_left_mono[OF Cons.IH b])
  also have "\<dots> = m (arrival T s (a#w)) * (iidW q (a#w) * (exp (2 * reject s) * ?L ?t w))"
    by (simp add: ac_simps)
  also have "\<dots> \<le> m (arrival T s (a#w)) * (iidW q (a#w) * ?L s (a#w))"
    by (intro mult_left_mono nn iid_nn q_nn overrun_exp)
  finally show ?case .
qed

lemma plain_cost:
  assumes "overrun T reject d s w \<le> 0"
  shows "weight T kernel s w \<le> iidW q w * exp (2*d) ^ length w"
proof -
  have eq: "overrun T reject d s w = 0" using assms overrun_nn by (rule antisym)
  have z: "\<And>s a. 1 * kernel s a \<le> 1 * (q a * exp (2 * reject s))"
    by (simp add: local_cost)
  show ?thesis using path_cost[of "\<lambda>_. 1" s w d, OF _ z]
    by (simp add: eq exp_of_nat2_mult[symmetric] ac_simps)
qed

lemma end_cost:
  assumes "overrun T reject d s w \<le> 0"
  shows "p s * weight T kernel s w \<le> p (arrival T s w) * (iidW q w * exp (2*d) ^ length w)"
proof -
  have eq: "overrun T reject d s w = 0" using assms overrun_nn by (rule antisym)
  show ?thesis using path_cost[where s=s and w=w and d=d, OF pos local_cost(2)]
    by (simp add: eq exp_of_nat2_mult[symmetric] ac_simps)
qed

end

end
