theory Weyl_Metric
  imports Window_Distance
begin

section \<open>The triangle inequality and a countable test for distance\<close>

lemma hits_sub:
  "hits (\<lambda>i. A i \<noteq> C i) s m \<le> hits (\<lambda>i. A i \<noteq> B i) s m + hits (\<lambda>i. B i \<noteq> C i) s m"
proof (induction m)
  case 0
  show ?case by simp
next
  case (Suc m)
  then show ?case by (auto simp: hits_Suc split: if_splits)
qed

lemma weyl_add:
  fixes A B C :: "nat \<Rightarrow> bool"
  assumes ab: "weyl_le (\<lambda>i. A i \<noteq> B i) x" and bc: "weyl_le (\<lambda>i. B i \<noteq> C i) y"
  shows "weyl_le (\<lambda>i. A i \<noteq> C i) (x+y)"
proof (unfold weyl_le_def, intro allI impI)
  fix a :: real
  assume lt: "x+y<a"
  obtain p where px: "x<p" and py: "y<a-p"
    using dense[of x "a-y"] lt by (auto simp: less_diff_eq add.commute)
  obtain m where m: "0<m" and small: "\<forall>s. real (hits (\<lambda>i. A i \<noteq> B i) s m) \<le> p * real m"
    using ab px unfolding weyl_le_def by blast
  obtain n where n: "0<n" and tiny: "\<forall>s. real (hits (\<lambda>i. B i \<noteq> C i) s n) \<le> (a-p) * real n"
    using bc py unfolding weyl_le_def by blast
  have one: "real (hits (\<lambda>i. A i \<noteq> C i) s (m*n)) \<le> a * real (m*n)" for s
  proof -
    have u: "real (hits (\<lambda>i. A i \<noteq> B i) s (m*n)) \<le> p * real (m*n)"
      by (rule hits_multi) (use small in blast)
    have v: "real (hits (\<lambda>i. B i \<noteq> C i) s (m*n)) \<le> (a-p) * real (m*n)"
      by (subst (1 2) mult.commute[of m n], rule hits_multi) (use tiny in blast)
    have h: "real (hits (\<lambda>i. A i \<noteq> C i) s (m*n)) \<le>
        real (hits (\<lambda>i. A i \<noteq> B i) s (m*n)) + real (hits (\<lambda>i. B i \<noteq> C i) s (m*n))"
      by (unfold of_nat_add[symmetric], rule of_nat_mono[OF hits_sub])
    show ?thesis using order_trans[OF h add_mono[OF u v]] by (simp add: algebra_simps)
  qed
  show "\<exists>l>0. \<forall>s. real (hits (\<lambda>i. A i \<noteq> C i) s l) \<le> a * real l"
    by (rule exI[of _ "m*n"], rule conjI, simp add: m n, rule allI, rule one)
qed

lemma distance_triangle:
  "distortion u w \<le> distortion u v + distortion v w"
proof (rule dist_ceiling)
  show "0 \<le> distortion u v + distortion v w" by (intro add_nonneg_nonneg dist_unit)
  have x: "holds u v (distortion u v)" by (rule dist_attained)
  have y: "holds v w (distortion v w)" by (rule dist_attained)
  show "holds u w (distortion u v + distortion v w)"
    unfolding holds_def by (intro allI, rule weyl_add[where B="\<lambda>i. v (_,i)"])
      (use x y in \<open>unfold holds_def, blast\<close>)+
qed

lemma distance_symmetric: "distortion u v = distortion v u"
proof -
  have eq: "holds u v M = holds v u M" for M by (simp add: holds_def eq_commute)
  show ?thesis unfolding distortion_def eq by simp
qed

lemma distance_refl [simp]: "distortion u u = 0"
  by (intro order_antisym dist_unit dist_ceiling order_refl) (simp add: holds_def zero_word)

lemma countable_weyl:
  "weyl_le P M \<longleftrightarrow> (\<forall>n::nat. \<exists>m>0. \<forall>s. real (hits P s m) \<le> (M+inverse (real (Suc n))) * real m)"
proof
  assume w: "weyl_le P M"
  show "\<forall>n::nat. \<exists>m>0. \<forall>s. real (hits P s m) \<le> (M+inverse (real (Suc n))) * real m"
    by (intro allI, rule w[unfolded weyl_le_def, rule_format]) simp
next
  assume all: "\<forall>n::nat. \<exists>m>0. \<forall>s. real (hits P s m) \<le> (M+inverse (real (Suc n))) * real m"
  show "weyl_le P M"
  proof (unfold weyl_le_def, intro allI impI)
    fix a :: real
    assume a: "M < a"
    have pos: "0<a-M" using a by simp
    obtain n where k: "inverse (real (Suc n)) < a-M" using reals_Archimedean[OF pos] by blast
    obtain m where m: "0<m" and cost: "\<forall>s. real (hits P s m) \<le> (M+inverse (real (Suc n))) * real m"
      using all[rule_format, of n] by blast
    have le: "M + inverse (real (Suc n)) \<le> a"
      by (rule less_imp_le) (use k in \<open>simp only: less_diff_eq add.commute\<close>)
    show "\<exists>m>0. \<forall>s. real (hits P s m) \<le> a * real m"
      by (rule exI[of _ m], rule conjI[OF m], rule allI, rule order_trans[OF _ mult_right_mono[OF le]])
         (use cost in auto)
  qed
qed

end
