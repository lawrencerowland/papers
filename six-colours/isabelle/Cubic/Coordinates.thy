theory Coordinates
  imports Addressing
begin

section \<open>Coordinates on one stretched edge\<close>

definition origin where
  "origin b u = 2^length u * address b u"

definition child where
  "child u j = u@[inv port j]"

definition halfH :: "nat \<Rightarrow> nat" where
  "halfH n = 1024 * 2048^n"

lemma double_half:
  "height n = 2 * halfH n"
  by (simp add: height_def halfH_def)

lemma origin_bound:
  "origin b u < 2048^length u"
proof -
  have "origin b u < (2::nat)^length u * 1024^length u"
    by (simp add: origin_def address_range)
  then show ?thesis by (simp only: power_mult_distrib[symmetric]) simp
qed

lemma target_bound: "origin b (child u j) < height (length u)"
  using origin_bound[of b "child u j"] by (simp add: height_def child_def)

lemma origin_le_target: "origin b u \<le> origin b (child u j)"
proof -
  have "address b u \<le> 2 * (1024*address b u + key b (inv port j))" by simp
  then have "2^length u * address b u \<le>
      2^length u * (2 * (1024*address b u + key b (inv port j)))"
    by (rule mult_le_mono2)
  then show ?thesis by (simp add: child_def origin_def ac_simps)
qed

lemma target_separation:
  assumes l: "length u=length v" and a: "address b u < address b v"
  shows "origin b (child u j) + 2^length u \<le> origin b (child v k)"
proof -
  have step: "1024 * address b u + key b (inv port j) < 1024 * address b v + key b (inv port k)"
    using a key_bound[of b "inv port j"] by linarith
  have h: "2 * (1024 * address b u + key b (inv port j)) + 1 \<le>
      2 * (1024 * address b v + key b (inv port k))"
    using mult_le_mono2[OF Suc_leI[OF step], of 2] by simp
  have "2^length v * (2 * (1024 * address b u + key b (inv port j)) + 1) \<le>
      2^length v * (2 * (1024 * address b v + key b (inv port k)))"
    by (rule mult_le_mono2[OF h])
  then show ?thesis by (simp add: child_def origin_def l distrib_left ac_simps)
qed

definition shift where
  "shift b n = (if b then halfH n else 0)"

definition along :: "bool \<Rightarrow> node \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "along b u j t = min (origin b (child u j)) (origin b u + 2*(t - shift b (length u)))"

lemma along_start [simp]:
  "along b u j 0 = origin b u"
  by (simp add: along_def min_absorb2 origin_le_target)

lemma along_finish [simp]:
  "along b u j (height (length u)) = origin b (child u j)"
proof -
  have le: "origin b (child u j) \<le> origin b u + 2 * (height (length u) - shift b (length u))"
    using target_bound[of b u j] by (cases b) (simp_all add: shift_def double_half)
  show ?thesis by (simp add: along_def min_absorb1 le)
qed

lemma along_close:
  "along b u j t \<le> along b u j (Suc t)"
  "along b u j (Suc t) \<le> along b u j t + 2"
  unfolding along_def
  by (auto simp: min_def split: if_splits)

lemma along_sep:
  assumes l: "length u=length v" and a: "address b u < address b v"
  shows "along b u j t + 2^length u \<le> along b v k t"
proof -
  have "2 ^ length v * Suc (address b u) \<le> 2 ^ length v * address b v"
    by (rule mult_le_mono2[OF Suc_leI[OF a]])
  then have s: "origin b u + 2^length u \<le> origin b v" by (simp add: origin_def l)
  have r: "origin b (child u j) + 2^length u \<le> origin b (child v k)"
    by (rule target_separation[OF l a])
  show ?thesis using s r
    by (auto simp: along_def l min_def split: if_splits)
qed

end
