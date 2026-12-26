theory Read_Backwards
  imports Several_Walks
begin

section \<open>Changing the initial end of one path\<close>

definition reference_bound where
  "reference_bound T q i n F B \<longleftrightarrow>
    (\<forall>s w. 0 \<le> F s w) \<and>
    (\<forall>u. (\<Sum>w\<in>wordsN n. iidW (independent q) w * F (inv (endpoint T i w) u) w) \<le> B)"

context fleet
begin

lemma independent_nn: "0 \<le> iidW (independent q) w"
  unfolding iid_joint by (intro prod_nonneg iid_nn E.q_nn)

lemma endpoint_inj: "inj (endpoint T i w)"
  unfolding endpoint_def[abs_def] by (rule bij_is_inj[OF E.arrival_bij])

lemma change_origin:
  assumes nn: "\<And>s w. 0 \<le> F s w"
  shows "(\<Sum>s\<in>W. p s * (weight (together T) joint (atS s) w * (if safe d s w then F s w else 0))) \<le>
    cost d ^ length w * (\<Sum>u\<in>W. p u * (iidW (independent q) w * F (inv (endpoint T i w) u) w))"
proof -
  let ?end = "endpoint T i w"
  let ?wc = "weight (together T) joint"
  let ?q = "iidW (independent q) w"
  let ?c = "cost d ^ length w"
  have posc: "0 \<le> ?c" by (intro zero_le_power order_less_imp_le cost_pos)
  have val: "0 \<le> ?q * F (inv ?end u) w" for u by (intro mult_nonneg_nonneg independent_nn nn)
  have point: "p s * (?wc (atS s) w * (if safe d s w then F s w else 0)) \<le>
      ?c * (p (?end s) * (?q * F s w))" for s
  proof (cases "safe d s w")
    case True
    then have "p s * ?wc (atS s) w \<le> p (?end s) * (?q * ?c)" by (rule joint_cost)
    from mult_right_mono[OF this nn[of s w]]
    show ?thesis by (simp only: True if_True ac_simps)
  next
    case False then show ?thesis
      by (simp only: if_False mult_zero_right, intro mult_nonneg_nonneg posc pos independent_nn nn)
  qed
  have "(\<Sum>s\<in>W. p s * (?wc (atS s) w * (if safe d s w then F s w else 0))) \<le>
      (\<Sum>s\<in>W. ?c * (p (?end s) * (?q * F s w)))"
    by (rule sum_mono) (rule point)
  also have "\<dots> = ?c * (\<Sum>u\<in>?end ` W. p u * (?q * F (inv ?end u) w))"
    by (subst sum.reindex[OF inj_on_subset[OF endpoint_inj subset_UNIV]])
       (simp add: o_def inv_f_f[OF endpoint_inj] sum_distrib_left)
  also have "\<dots> \<le> ?c * (\<Sum>u\<in>W. p u * (?q * F (inv ?end u) w))"
    by (intro mult_left_mono posc bound_extend val finite_imageI W_fin)
  finally show ?thesis .
qed

lemma read_backwards:
  assumes ref: "reference_bound T q i n F B"
  shows "(\<Sum>s\<in>W. p s * J s n (\<lambda>w. if safe d s w then F s w else 0)) \<le> cost d ^ n * B"
proof -
  let ?g = "\<lambda>u w. iidW (independent q) w * F (inv (endpoint T i w) u) w"
  have nn: "0 \<le> F s w" for s w using ref unfolding reference_bound_def by blast
  have b: "(\<Sum>w\<in>wordsN n. ?g u w) \<le> B" for u using ref unfolding reference_bound_def by blast
  have pc: "0 \<le> cost d ^ n" by (intro zero_le_power order_less_imp_le cost_pos)
  have "(\<Sum>s\<in>W. p s * J s n (\<lambda>w. if safe d s w then F s w else 0)) =
    (\<Sum>w\<in>wordsN n. \<Sum>s\<in>W. p s * (weight (together T) joint (atS s) w * (if safe d s w then F s w else 0)))"
    by (simp only: walkE_def sum_distrib_left, rule sum.swap)
  also have "\<dots> \<le> (\<Sum>w\<in>wordsN n. cost d ^ n * (\<Sum>u\<in>W. p u * ?g u w))"
    by (intro sum_mono) (use change_origin[OF nn, where d=d and i=i] in auto)
  also have "\<dots> = cost d ^ n * (\<Sum>u\<in>W. p u * (\<Sum>w\<in>wordsN n. ?g u w))"
    by (simp only: sum_distrib_left, rule sum.swap)
  also have "\<dots> \<le> cost d ^ n * (\<Sum>u\<in>W. p u * B)"
    by (intro mult_left_mono pc sum_mono pos b)
  also have "\<dots> = cost d ^ n * B" by (simp only: sum_distrib_right[symmetric] mass mult_1_left)
  finally show ?thesis .
qed

end

end
