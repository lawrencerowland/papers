theory Conservation
  imports Tree_Flow
begin

section \<open>Conservation holds for every route\<close>

lemma stage_total:
  assumes a: "n<length z"
  shows "(\<Sum>d\<in>UNIV. \<Sum>i\<in>UNIV. \<Sum>e\<in>chosen n i z d. model.diff e S) =
    real routes * (\<Sum>u\<in>active (take n z). mark S (at_node u)) -
      (\<Sum>v\<in>active (take (Suc n) z). mark S (at_node v))"
proof -
  let ?z = "take n z"
  let ?g = "\<lambda>u. mark S (at_node u)"
  have nextsum: "(\<Sum>d\<in>UNIV. \<Sum>u\<in>active ?z. ?g (u@[(z!n,d)])) =
      (\<Sum>v\<in>active (take (Suc n) z). ?g v)"
    by (simp only: take_Suc_conv_app_nth[OF a] sum_children, rule sum.swap)
  show ?thesis by (simp only: chosen_sum sum_subtractf nextsum sum_constant real_extra)
qed

lemma stage_conservation:
  assumes a: "n<length z"
  shows "(\<Sum>i\<in>UNIV. model.net chosen n i S z) =
    density S (take n z) - density S (take (Suc n) z)"
proof -
  let ?g = "\<lambda>i d. \<Sum>e\<in>chosen n i z d. model.diff e S"
  have "(\<Sum>i\<in>UNIV. model.net chosen n i S z) =
    (\<Sum>i\<in>UNIV. \<Sum>d\<in>UNIV. ?g i d) / widthN n / real routes"
    by (simp only: model.net_def model.current_def sum_divide_distrib)
  also have "\<dots> = (\<Sum>d\<in>UNIV. \<Sum>i\<in>UNIV. ?g i d) / widthN n / real routes"
    by (subst sum.swap) (rule refl)
  also have "\<dots> = density S (take n z) - density S (take (Suc n) z)"
  proof -
    have h: "length (take n z)=n" "length (take (Suc n) z)=Suc n" using a by simp_all
    have suc: "widthN (Suc n) = widthN n * real routes"
      by (simp add: widthN_def mult.commute)
    show ?thesis
      by (simp only: stage_total[OF a] density_def h suc)
         (simp add: diff_divide_distrib divide_divide_eq_left extra_nonzero routes_def)
  qed
  finally show ?thesis .
qed

lemma sum_interval_ends:
  fixes f::"nat \<Rightarrow> real"
  assumes le: "N\<le>H"
  shows "(\<Sum>n\<in>{N..<H}. f n - f (Suc n)) = f N - f H"
proof -
  have m: "{0..<a} = {..<a}" for a::nat by auto
  have eq: "(\<Sum>n\<in>{0..<H}. f n - f (Suc n)) - (\<Sum>n\<in>{0..<N}. f n - f (Suc n)) =
      (\<Sum>n\<in>{N..<H}. f n - f (Suc n))"
    by (rule sum_diff_nat_ivl[OF le0 le])
  then show ?thesis by (simp add: m sum_lessThan_telescope')
qed

lemma route_conservation:
  assumes z: "length z=H" and le: "N\<le>H"
  shows "(\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. model.net chosen n i S (take (Suc n) z)) =
      density S (take N z) - density S z"
proof -
  have loc: "(\<Sum>i\<in>UNIV. model.net chosen n i S (take (Suc n) z)) =
      density S (take n z) - density S (take (Suc n) z)" if h: "n\<in>{N..<H}" for n
  proof -
    have a: "n<length (take (Suc n) z)" using h z by simp
    show ?thesis by (simp only: stage_conservation[OF a]) simp
  qed
  have "(\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. model.net chosen n i S (take (Suc n) z)) =
      (\<Sum>n\<in>{N..<H}. density S (take n z) - density S (take (Suc n) z))"
    by (intro sum.cong refl loc)
  also have "\<dots> = density S (take N z) - density S (take H z)"
    by (rule sum_interval_ends[where f="\<lambda>n. density S (take n z)", OF le])
  also have "\<dots> = density S (take N z) - density S z" by (simp add: z)
  finally show ?thesis .
qed

end
