theory Uniform_Samples
  imports Small_Expansion Lattice_Samples
begin

section \<open>Uniform distributions on finite families\<close>

definition equiprobable :: "'s set \<Rightarrow> 's \<Rightarrow> real" where
  "equiprobable W s = mark W s / real (card W)"

lemma total_mark:
  assumes "W\<subseteq>U" "finite U"
  shows "(\<Sum>t\<in>U. mark W t) = real (card W)"
proof -
  have "(\<Sum>t\<in>U. mark W t) = (\<Sum>t\<in>W. mark W t)"
    by (rule sum.mono_neutral_right[OF assms(2,1)]) (simp add: mark_def)
  also have "\<dots> = (\<Sum>t\<in>W. 1)" by (intro sum.cong refl) (simp add: mark_def)
  finally show ?thesis by simp
qed

lemma uniform_sample:
  assumes f: "finite W" and w: "W\<noteq>{}"
  shows "sample W (equiprobable W)"
proof
  show "finite W" by fact
  show "0\<le>equiprobable W s" for s by (auto simp: equiprobable_def mark_def)
  show "s\<notin>W \<Longrightarrow> equiprobable W s=0" for s by (simp add: equiprobable_def mark_def)
  have pos: "0 < card W" using f w by (simp add: card_gt_0_iff)
  show "(\<Sum>s\<in>W. equiprobable W s) = 1"
    by (simp only: equiprobable_def sum_divide_distrib[symmetric] total_mark[OF subset_refl f])
       (use pos in simp)
qed

lemma mark_difference:
  assumes a: "A\<subseteq>U" and b: "B\<subseteq>U"
  shows "abs (mark A s - mark B s) \<le> 2 * mark U s - mark A s - mark B s"
  using a b by (auto simp: mark_def split: if_splits)

lemma mark_variation:
  assumes v: "finite V" and u: "finite U" and a: "A\<subseteq>U" and b: "B\<subseteq>U"
  shows "(\<Sum>s\<in>V. abs (mark A s - mark B s)) \<le>
      2 * real (card U) - real (card A) - real (card B)"
proof -
  have f: "finite (V\<union>U)" using v u by simp
  have "(\<Sum>s\<in>V. abs (mark A s - mark B s)) \<le> (\<Sum>s\<in>V\<union>U. abs (mark A s - mark B s))"
    by (rule sum_mono2[OF f Un_upper1]) simp
  also have "\<dots> \<le> (\<Sum>s\<in>V\<union>U. 2 * mark U s - mark A s - mark B s)"
    by (intro sum_mono mark_difference a b)
  also have "\<dots> = 2 * real (card U) - real (card A) - real (card B)"
    by (simp only: sum_subtractf sum_distrib_left[symmetric] total_mark[OF Un_upper2 f]
        total_mark[OF subset_trans[OF a Un_upper2] f] total_mark[OF subset_trans[OF b Un_upper2] f])
  finally show ?thesis .
qed

lemma sample_variation:
  assumes v: "finite V" and u: "finite U" and f: "inj f"
    and a: "W\<subseteq>U" and b: "f ` W\<subseteq>U"
  shows "(\<Sum>s\<in>V. abs (equiprobable W s - equiprobable W (f s))) \<le>
      (2 * real (card U) - 2 * real (card W)) / real (card W)"
proof -
  let ?g = "\<lambda>s. abs (mark (f ` W) s - mark W s)"
  have t: "(\<Sum>s\<in>V. abs (mark W s - mark W (f s))) = (\<Sum>s\<in>f ` V. ?g s)"
    by (subst sum.reindex[OF inj_on_subset[OF f subset_UNIV]])
       (simp add: o_def mark_def inj_image_mem_iff[OF f])
  have "(\<Sum>s\<in>V. abs (equiprobable W s - equiprobable W (f s))) =
      (\<Sum>s\<in>f ` V. ?g s) / real (card W)"
    by (simp only: t[symmetric] sum_divide_distrib equiprobable_def
        diff_divide_distrib[symmetric] abs_divide abs_of_nat)
  also have "\<dots> \<le> (2 * real (card U) - real (card (f ` W)) - real (card W)) / real (card W)"
    by (rule divide_right_mono[OF mark_variation[OF finite_imageI[OF v] u b a]]) simp
  also have "\<dots> = (2 * real (card U) - 2 * real (card W)) / real (card W)"
    by (simp add: card_image[OF inj_on_subset[OF f subset_UNIV]] algebra_simps)
  finally show ?thesis .
qed

end
