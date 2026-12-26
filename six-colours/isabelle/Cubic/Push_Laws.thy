theory Push_Laws
  imports Lattice_Moves
begin

section \<open>Pushing a finite test through a map of sample spaces\<close>

lemma image_inj:
  assumes "inj f"
  shows "inj (image f)"
  by (rule injI) (simp only: inj_on_image_eq_iff[OF assms subset_UNIV subset_UNIV])

lemma image_involution:
  assumes "\<And>x. g (f x) = x"
  shows "g ` (f ` S) = S"
  by (simp add: image_image assms)

lemma image_bij: "bij f \<Longrightarrow> bij (image f)"
  by (rule bij_betw_byWitness[where f'="image (inv f)"])
     (simp_all add: image_image inv_f_f bij_is_inj surj_f_inv_f bij_is_surj)

context sample
begin

definition push where
  "push f t = (\<Sum>s\<in>W. if f s=t then p s else 0)"

lemma push_as_sum:
  assumes "finite U" "W\<subseteq>U"
  shows "push f t = (\<Sum>s\<in>U. if f s=t then p s else 0)"
  unfolding push_def by (rule sum.mono_neutral_left[OF assms]) (simp add: outside)

lemma pushed_sample:
  "sample (f ` W) (push f)"
proof
  show "finite (f ` W)" by (intro finite_imageI W_fin)
  show "0 \<le> push f t" for t by (unfold push_def, rule sum_nonneg) (simp add: pos)
  show "t\<notin>f ` W \<Longrightarrow> push f t = 0" for t
    by (unfold push_def, rule sum.neutral) (auto simp: image_iff)
  have "(\<Sum>t\<in>f ` W. push f t) = (\<Sum>s\<in>W. \<Sum>t\<in>f ` W. if f s=t then p s else 0)"
    by (unfold push_def, rule sum.swap)
  also have "\<dots> = (\<Sum>s\<in>W. p s)"
    by (intro sum.cong refl, subst sum.delta'[OF finite_imageI[OF W_fin]]) auto
  finally show "(\<Sum>t\<in>f ` W. push f t) = 1" using mass by simp
qed

lemma mapped_contraction:
  assumes g: "bij g" and h: "inj h"
    and equiv: "\<And>s. f (g s) = h (f s)"
    and test: "\<And>U. finite U \<Longrightarrow> (\<Sum>s\<in>U. abs (p s - p (g s))) \<le> e"
    and fin: "finite V"
  shows "(\<Sum>t\<in>V. abs (push f t - push f (h t))) \<le> e"
proof -
  let ?U = "W \<union> inv g ` W"
  have u: "finite ?U" by (simp add: W_fin)
  have su: "W \<subseteq> g ` ?U"
  proof
    fix s assume s: "s\<in>W"
    then have "inv g s \<in> ?U" by auto
    then show "s\<in>g ` ?U" by (rule image_eqI[where x="inv g s", rotated]) (simp add: surj_f_inv_f[OF bij_is_surj[OF g]])
  qed
  have alt: "push f (h t) = (\<Sum>s\<in>?U. if f s=t then p (g s) else 0)" for t
    by (subst push_as_sum[OF finite_imageI[OF u] su],
        subst sum.reindex[OF inj_on_subset[OF bij_is_inj[OF g] subset_UNIV]])
       (simp add: o_def equiv inj_eq[OF h])
  have var: "abs (push f t - push f (h t)) \<le> (\<Sum>s\<in>?U. if f s=t then abs (p s - p (g s)) else 0)" for t
  proof -
    have ex: "push f t - push f (h t) = (\<Sum>s\<in>?U. if f s=t then p s - p (g s) else 0)"
      by (subst alt, subst push_as_sum[OF u Un_upper1], subst sum_subtractf[symmetric],
          intro sum.cong refl) simp
    show ?thesis by (subst ex, rule order_trans[OF sum_abs]) (intro sum_mono, simp)
  qed
  have "(\<Sum>t\<in>V. abs (push f t - push f (h t))) \<le>
      (\<Sum>t\<in>V. \<Sum>s\<in>?U. if f s=t then abs (p s - p (g s)) else 0)"
    by (rule sum_mono) (rule var)
  also have "\<dots> = (\<Sum>s\<in>?U. \<Sum>t\<in>V. if f s=t then abs (p s - p (g s)) else 0)" by (rule sum.swap)
  also have "\<dots> \<le> (\<Sum>s\<in>?U. abs (p s - p (g s)))"
    by (rule sum_mono, subst sum.delta'[OF fin]) simp
  also have "\<dots> \<le> e" by (rule test[OF u])
  finally show ?thesis .
qed

end

end
