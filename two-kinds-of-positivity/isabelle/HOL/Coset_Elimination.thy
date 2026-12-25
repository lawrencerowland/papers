theory Coset_Elimination
  imports Coset_Relations
begin

context perms_on
begin

definition lower :: "(nperm \<Rightarrow> real) \<Rightarrow> nperm set" where
  "lower F = {h\<in>P. \<exists>g\<in>P. F g\<noteq>0 \<and> (h=g \<or> earlier h g)}"

lemma lower_finite: "finite (lower F)"
  by (rule finite_subset[OF _ finite_permutations[OF fin]]) (auto simp: lower_def)

lemma earlier_max:
  assumes "finite A" "A\<noteq>{}"
  shows "\<exists>g\<in>A. \<forall>h\<in>A. \<not>earlier g h"
  using assms
proof (induction A rule: finite_induct)
  case empty then show ?case by simp
next
  case (insert x A)
  show ?case
  proof (cases "A={}")
    case True then show ?thesis by simp
  next
    case False
    obtain g where g: "g\<in>A" "\<forall>h\<in>A. \<not>earlier g h" using insert.IH[OF False] by blast
    show ?thesis
    proof (cases "earlier g x")
      case True
      have "\<forall>h\<in>A. \<not>earlier x h" using earlier_trans[OF True] g(2) by blast
      then show ?thesis by (intro bexI[of _ x]) auto
    next
      case False then show ?thesis using g by (intro bexI[of _ g]) auto
    qed
  qed
qed

lemma reduce_lower:
  assumes g: "g\<in>P" and nz: "F g\<noteq>0" and top: "\<And>h. h\<in>P \<Longrightarrow> earlier g h \<Longrightarrow> F h=0"
    and peak: "E g=1" and early: "\<forall>h\<in>P. E h\<noteq>0 \<longrightarrow> h=g \<or> earlier h g"
  shows "card (lower (\<lambda>h. F h - F g * E h)) < card (lower F)"
proof -
  let ?J = "\<lambda>h. F h - F g * E h"
  have inc: "lower ?J \<subseteq> lower F"
  proof
    fix h assume h: "h\<in>lower ?J"
    then obtain k where k: "h\<in>P" "k\<in>P" "?J k\<noteq>0" "h=k \<or> earlier h k" unfolding lower_def by blast
    show "h\<in>lower F"
    proof (cases "F k=0")
      case False then show ?thesis using k unfolding lower_def by blast
    next
      case True then have "E k\<noteq>0" using k(3) by auto
      then have "k=g \<or> earlier k g" using early k(2) by blast
      then have "h=g \<or> earlier h g" using k(4) earlier_trans by blast
      then show ?thesis using k(1) g nz unfolding lower_def by blast
    qed
  qed
  have out: "g\<notin>lower ?J"
  proof
    assume "g\<in>lower ?J"
    then obtain h where h: "h\<in>P" "?J h\<noteq>0" "g=h \<or> earlier g h" unfolding lower_def by blast
    have "g\<noteq>h" using h(2) peak by auto
    then have gt: "earlier g h" using h(3) by simp
    have "E h\<noteq>0" using h(2) top[OF h(1) gt] by auto
    then have "earlier h g" using early h(1) \<open>g\<noteq>h\<close> by auto
    then have "earlier g g" by (rule earlier_trans[OF gt])
    then show False by simp
  qed
  have inside: "g\<in>lower F" using g nz unfolding lower_def by blast
  show ?thesis by (rule psubset_card_mono[OF lower_finite]) (use inside inc out in blast)
qed

theorem orthogonal_relations:
  assumes pl: "plain_eq f" and sg: "signed_eq F"
  shows "(\<Sum>h\<in>P. f h * F h) = 0"
  using sg
proof (induction F rule: measure_induct_rule[of "\<lambda>F. card (lower F)"])
  case (less F)
  let ?A = "{g\<in>P. F g\<noteq>0}"
  show ?case
  proof (cases "?A={}")
    case True
    then have "\<forall>g\<in>P. F g=0" by blast
    then show ?thesis by (intro sum.neutral ballI) auto
  next
    case False
    have finA: "finite ?A" by (rule finite_subset[OF _ finite_permutations[OF fin]]) auto
    obtain g where first: "g\<in>?A" "\<forall>h\<in>?A. \<not>earlier g h" using earlier_max[OF finA False] by blast
    have g: "g\<in>P" and nz: "F g\<noteq>0" using first by auto
    have top: "\<And>h. h\<in>P \<Longrightarrow> earlier g h \<Longrightarrow> F h=0" using first(2) by blast
    obtain a b :: nperm where few: "card (a ` X)<t" and atg: "sends a b g=1"
      and peak: "\<forall>h\<in>P. sends a b h\<noteq>0 \<longrightarrow> h=g \<or> earlier h g"
      using peak_indicator[OF less.prems g nz top] by blast
    let ?J = "\<lambda>h. F h - F g * sends a b h"
    have step: "signed_eq ?J" by (rule minus_eq[OF less.prems signed_sends[OF few]])
    have zero: "(\<Sum>h\<in>P. f h * ?J h) = 0"
      by (rule less.IH[OF reduce_lower[where E="sends a b" and F=F, OF g nz top atg peak] step])
    have eq: "(\<Sum>h\<in>P. f h * ?J h) = (\<Sum>h\<in>P. f h * F h) - F g * (\<Sum>h\<in>P. f h * sends a b h)"
      by (simp only: sum_distrib_left sum_subtractf[symmetric])
         (intro sum.cong[OF refl], simp only: right_diff_distrib mult.left_commute)
    show ?thesis using zero eq plain_sends[OF few pl, of b] by simp
  qed
qed

theorem simultaneous_vanishing:
  assumes pl: "plain_eq f" and sg: "signed_eq f" and g: "g permutes X"
  shows "f g = 0"
proof -
  have pos: "\<And>h. h\<in>P \<Longrightarrow> 0 \<le> f h * f h" by simp
  have "\<forall>h\<in>P. f h * f h = 0"
    by (rule iffD1[OF sum_nonneg_eq_0_iff[OF finite_permutations[OF fin] pos] orthogonal_relations[OF pl sg]])
  then show ?thesis using g by auto
qed

end

end
