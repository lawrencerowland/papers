theory Path_Cover
  imports Read_Backwards
begin

section \<open>Protecting all prefixes on the same sample\<close>

context fleet
begin

definition average where
  "average H G = (\<Sum>s\<in>W. p s * J s H (G s))"

lemma average_mono:
  assumes "\<And>s w. s\<in>W \<Longrightarrow> length w = H \<Longrightarrow> F s w \<le> G s w"
  shows "average H F \<le> average H G"
  unfolding average_def by (intro sum_mono mult_left_mono pos walkE_mono jnn assms)

lemma average_sum:
  "average H (\<lambda>s w. \<Sum>i\<in>I. G i s w) = (\<Sum>i\<in>I. average H (G i))"
  unfolding average_def by (simp only: walkE_sum sum_distrib_left, rule sum.swap)

lemma average_plus:
  "average H (\<lambda>s w. F s w + G s w) = average H F + average H G"
  by (simp only: average_def walkE_plus distrib_left sum.distrib)

lemma average_const [simp]: "average H (\<lambda>s w. c) = c"
  by (simp only: average_def walkE_const[OF jone] sum_distrib_right[symmetric] mass mult_1_left)

definition seen where
  "seen d n F s w = (if safe d s (take n w) then F s (take n w) else 0)"

definition fault where
  "fault d i s w = (if loss d s i w > 0 then 1 else 0::real)"

lemma seen_bound:
  assumes ref: "reference_bound T q i n F B" and le: "n\<le>H"
  shows "average H (seen d n F) \<le> cost d ^ n * B"
proof -
  have "J s H (seen d n F s) = J s n (\<lambda>v. if safe d s v then F s v else 0)" for s
    unfolding seen_def[abs_def]
    by (rule walkE_prefix[where F="\<lambda>v. if safe d s v then F s v else 0", OF jone le])
  then show ?thesis unfolding average_def using read_backwards[OF ref, where d=d] by simp
qed

lemma fault_bound:
  assumes near: "\<And>a. (\<Sum>s\<in>W. abs (p s - p (T i s a))) \<le> e" and d: "0<d"
  shows "average H (fault d i) \<le> e/d"
proof -
  let ?f = "\<lambda>s v. if 0 < overrun (T i) (E.reject i) d s v then d else 0"
  have eq: "d * J s H (fault d i s) = walkE (T i) (E.kernel i) s H (?f s)" for s
  proof -
    have "d * J s H (fault d i s) = J s H (\<lambda>w. ?f s (component i w))"
      by (simp only: walkE_scale[symmetric], simp add: fault_def if_distrib cong: if_cong)
    also have "\<dots> = walkE (T i) (E.kernel i) s H (?f s)"
      by (rule marginal_path[where F="?f s", OF E.kernel_one])
    finally show ?thesis .
  qed
  have "average H (fault d i) * d = (\<Sum>s\<in>W. p s * (d * J s H (fault d i s)))"
    by (simp add: average_def sum_distrib_right sum_distrib_left ac_simps)
  also have "\<dots> = (\<Sum>s\<in>W. p s * walkE (T i) (E.kernel i) s H (?f s))" by (simp only: eq)
  also have "\<dots> \<le> (\<Sum>s\<in>W. p s * E.reject i s)" by (rule E.chain.maximal_estimate[OF E.reject_nn])
  also have "\<dots> \<le> e" by (rule E.reject_mean[OF near])
  finally show ?thesis using d by (simp add: le_divide_eq)
qed

lemma fault_cover:
  assumes "\<not> safe d s w"
  shows "1 \<le> (\<Sum>i\<in>UNIV. fault d i s w)"
proof -
  obtain i where i: "0 < loss d s i w" using assms by (auto simp: safe_def not_le)
  have "1 = fault d i s w" by (simp add: fault_def i)
  also have "\<dots> \<le> (\<Sum>j\<in>UNIV. fault d j s w)"
    by (intro member_le_sum) (simp_all add: fault_def)
  finally show ?thesis .
qed

lemma cover_estimate:
  assumes near: "\<And>i a. (\<Sum>s\<in>W. abs (p s - p (T i s a))) \<le> e"
      and d: "0<d"
      and ref: "\<And>n i. n\<in>I \<Longrightarrow> reference_bound T q i (Suc n) (F n i) (B n)"
      and le: "\<And>n. n\<in>I \<Longrightarrow> n < H"
      and cover: "\<And>s w. s\<in>W \<Longrightarrow> length w=H \<Longrightarrow> 1 \<le> (\<Sum>n\<in>I. \<Sum>i\<in>UNIV. F n i s (take (Suc n) w))"
  shows "1 \<le> real (card (UNIV::'i set)) * (e/d) +
      (\<Sum>n\<in>I. real (card (UNIV::'i set)) * (cost d ^ Suc n * B n))"
proof -
  let ?f = "\<lambda>s w. \<Sum>i\<in>UNIV. fault d i s w"
  let ?g = "\<lambda>n i. seen d (Suc n) (F n i)"
  let ?z = "\<lambda>s w. \<Sum>n\<in>I. \<Sum>i\<in>UNIV. ?g n i s w"
  have fpos: "0 \<le> ?f s w" for s w by (rule sum_nonneg) (simp add: fault_def if_distrib cong: if_cong)
  have zpos: "0 \<le> ?z s w" for s w
    by (intro sum_nonneg) (use ref in \<open>auto simp: reference_bound_def seen_def\<close>)
  have point: "1 \<le> ?f s w + ?z s w" if s: "s\<in>W" and w: "length w=H" for s w
  proof (cases "safe d s w")
    case True
    have "1 \<le> ?z s w" using cover[OF s w] by (simp only: seen_def safe_prefix[OF True] if_True)
    then show ?thesis using fpos[of s w] by linarith
  next
    case False then show ?thesis using fault_cover[of d s w] zpos[of s w] by linarith
  qed
  have "1 = average H (\<lambda>s w. 1)" by simp
  also have "\<dots> \<le> average H (\<lambda>s w. ?f s w + ?z s w)" by (rule average_mono[OF point])
  also have "\<dots> = (\<Sum>i\<in>UNIV. average H (fault d i)) +
      (\<Sum>n\<in>I. \<Sum>i\<in>UNIV. average H (?g n i))"
    by (simp only: average_plus average_sum)
  also have "\<dots> \<le> (\<Sum>i\<in>(UNIV::'i set). e/d) +
      (\<Sum>n\<in>I. \<Sum>i\<in>(UNIV::'i set). cost d ^ Suc n * B n)"
    by (intro add_mono sum_mono fault_bound[OF near d] seen_bound[OF ref])
       (meson le Suc_leI)+
  finally show ?thesis by simp
qed

end

end
