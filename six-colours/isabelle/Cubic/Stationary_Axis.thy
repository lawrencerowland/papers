theory Stationary_Axis
  imports Coordinates
begin

section \<open>One coordinate always stays on a coarse grid\<close>

definition fixed_axis :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "fixed_axis n t \<longleftrightarrow> t \<le> halfH n"

definition track where
  "track b u j t k = along b u j t + (if b=fixed_axis (length u) t then 0 else k)"

lemma stationary_value:
  "along (fixed_axis (length u) t) u j t =
    (if t \<le> halfH (length u) then origin True u else origin False (child u j))"
proof (cases "t \<le> halfH (length u)")
  case True then show ?thesis
    by (simp add: fixed_axis_def along_def shift_def origin_le_target min_absorb2)
next
  case False
  have "origin False (child u j) \<le> origin False u + 2*t"
    using target_bound[of False u j] False by (simp only: double_half)
  then show ?thesis by (simp add: False fixed_axis_def along_def shift_def min_absorb1)
qed

lemma coarse_grid:
  assumes "b=fixed_axis (length u) t"
  shows "2^length u dvd track b u j t k"
proof -
  have h: "2^length u dvd origin False (child u j)"
    by (simp add: child_def origin_def ac_simps)
  have s: "2^length u dvd origin True u" by (simp add: origin_def)
  show ?thesis using h s by (simp add: assms track_def stationary_value)
qed

lemma fixed_small:
  assumes "b=fixed_axis (length u) t"
  shows "track b u j t k < height (length u)"
  by (simp only: track_def assms if_True simp_thms add_0_right along_def)
     (intro order_le_less_trans[OF min.cobounded1] target_bound)

lemma across_distinct:
  assumes l: "length u=length v" and a: "address b u < address b v" and k: "k\<le>length u"
  shows "track b u j t k < track b v r t m"
proof -
  have lt: "k < 2^length u" by (rule le_less_trans[OF k less_exp])
  show ?thesis
    using along_sep[OF l a, of j t r] lt by (auto simp: track_def)
qed

lemma station_injective:
  assumes l: "length u=length v" and k: "k\<le>length u" and m: "m\<le>length v"
    and a: "\<And>b. track b u j t k = track b v j t m"
  shows "u=v \<and> k=m"
proof -
  have same: "address b u=address b v" for b
  proof (rule order_antisym)
    show "address b u \<le> address b v"
      by (rule ccontr) (use across_distinct[OF l[symmetric] _ m, where b=b and j=j and t=t and r=j and m=k] a[of b] in \<open>simp add: not_le\<close>)
    show "address b v \<le> address b u"
      by (rule ccontr) (use across_distinct[OF l _ k, where b=b and j=j and t=t and r=j and m=m] a[of b] in \<open>simp add: not_le\<close>)
  qed
  have uv: "u=v" by (rule address_inj[OF l same])
  have "k=m" using a[of "\<not>fixed_axis (length u) t"] by (simp add: uv track_def)
  then show ?thesis by (simp add: uv)
qed

end
