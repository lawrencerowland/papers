theory Threshold_Scores
  imports Complex_Main
begin

section \<open>Uniform lists at positive thresholds\<close>

definition bounded_lists :: "'a set \<Rightarrow> ('a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> bool" where
  "bounded_lists A f z R \<longleftrightarrow>
    (\<forall>t>0. \<bar>sum f {x\<in>A. t \<le> z x}\<bar> \<le> real (card {x\<in>A. t \<le> z x}) * R)"

lemma positive_part_bound:
  assumes fin: "finite A" and nn: "\<And>x. x\<in>A \<Longrightarrow> 0 \<le> z x"
    and levels: "bounded_lists A f z R" and bound: "card {x\<in>A. 0 < z x} \<le> n"
  shows "\<bar>\<Sum>x\<in>A. z x * f x\<bar> \<le> sum z A * R"
  using nn levels bound
proof (induction n arbitrary: z)
  case 0
  have empty: "{x\<in>A. 0 < z x} = {}" using "0.prems"(3) fin by auto
  have "\<And>x. x\<in>A \<Longrightarrow> z x = 0" using empty "0.prems"(1) by (auto simp: le_neq_trans less_le)
  then show ?case by simp
next
  case (Suc n)
  let ?U = "{x\<in>A. 0 < z x}"
  show ?case
  proof (cases "?U={}")
    case True
    have "\<And>x. x\<in>A \<Longrightarrow> z x = 0" using True Suc.prems(1) by (auto simp: less_le)
    then show ?thesis by simp
  next
    case False
    have fu: "finite ?U" using fin by simp
    let ?m = "Min (z ` ?U)"
    have small: "\<And>x. x\<in>?U \<Longrightarrow> ?m \<le> z x" by (rule Min_le[OF finite_imageI[OF fu]], simp)
    have mi: "?m \<in> z ` ?U" by (rule Min_in[OF finite_imageI[OF fu]]) (use False in blast)
    obtain a where a: "a\<in>?U" "z a = ?m" using mi by (elim imageE) metis
    have pos: "0 < ?m" using a by auto
    have level: "{x\<in>A. ?m \<le> z x} = ?U" using small pos by auto
    have old: "\<bar>sum f ?U\<bar> \<le> real (card ?U) * R"
      using Suc.prems(2)[unfolded bounded_lists_def, rule_format, OF pos] by (simp only: level)
    let ?w = "\<lambda>x. max 0 (z x - ?m)"
    have fewer: "card {x\<in>A. 0 < ?w x} \<le> n"
    proof -
      have missed: "a\<notin>{x\<in>A. 0 < ?w x}" using a(2) by simp
      have ss: "{x\<in>A. 0 < ?w x} \<subseteq> ?U" using pos by (auto simp: max_def)
      have "{x\<in>A. 0 < ?w x} \<subset> ?U" using ss a(1) missed by blast
      then have "card {x\<in>A. 0 < ?w x} < card ?U" by (rule psubset_card_mono[OF fu])
      then show ?thesis using Suc.prems(3) by arith
    qed
    have inherited: "bounded_lists A f ?w R"
    proof (unfold bounded_lists_def, intro allI impI)
      fix t :: real assume t: "0<t"
      have eq: "{x\<in>A. t \<le> ?w x} = {x\<in>A. ?m+t \<le> z x}" using t by (auto simp: le_max_iff_disj le_diff_eq add.commute)
      have "?m+t>0" using pos t by simp
      then show "\<bar>sum f {x\<in>A. t \<le> ?w x}\<bar> \<le> real (card {x\<in>A. t \<le> ?w x}) * R"
        using Suc.prems(2) unfolding eq bounded_lists_def by auto
    qed
    have rest: "\<bar>\<Sum>x\<in>A. ?w x * f x\<bar> \<le> (\<Sum>x\<in>A. ?w x) * R"
      by (rule Suc.IH[OF _ inherited fewer]) simp
    have point: "\<And>x. x\<in>A \<Longrightarrow> z x = ?w x + (if x\<in>?U then ?m else 0)"
      using Suc.prems(1) small pos by (auto simp: max_def, force simp: le_neq_trans less_le)
    have split: "\<And>g. (\<Sum>x\<in>A. z x * g x) = (\<Sum>x\<in>A. ?w x * g x) + ?m * sum g ?U"
    proof -
      fix g :: "'a \<Rightarrow> real"
      have "(\<Sum>x\<in>A. z x * g x) = (\<Sum>x\<in>A. ?w x * g x + (if 0 < z x then ?m * g x else 0))"
        proof (rule sum.cong[OF refl])
        fix x assume x: "x\<in>A"
        have d: "z x * g x = (?w x + (if x\<in>?U then ?m else 0)) * g x" by (rule arg_cong[OF point[OF x], where f="\<lambda>a. a*g x"])
        show "z x * g x = ?w x * g x + (if 0 < z x then ?m * g x else 0)"
          using d x by (auto simp: distrib_right)
      qed
      also have "\<dots> = (\<Sum>x\<in>A. ?w x * g x) + ?m * sum g ?U"
        by (simp only: sum.distrib sum.inter_filter[OF fin] sum_distrib_left if_distrib[where f="(\<lambda>s. ?m*s)"] mult_zero_right)
      finally show "(\<Sum>x\<in>A. z x * g x) = (\<Sum>x\<in>A. ?w x * g x) + ?m * sum g ?U" .
    qed
    have total: "sum z A = (\<Sum>x\<in>A. ?w x) + ?m * real (card ?U)" using split[of "\<lambda>_. 1"] by simp
    have piece: "\<bar>?m * sum f ?U\<bar> \<le> ?m * real (card ?U) * R"
      using mult_left_mono[OF old less_imp_le[OF pos]] by (simp only: abs_mult abs_of_pos[OF pos] mult.assoc)
    show ?thesis unfolding split[of f] total distrib_right using rest piece by linarith
  qed
qed

theorem signed_level_bound:
  fixes f z :: "'a \<Rightarrow> real"
  assumes fin: "finite A"
    and plus: "bounded_lists A f (\<lambda>x. max 0 (z x)) R"
    and minus: "bounded_lists A f (\<lambda>x. max 0 (-z x)) R"
  shows "\<bar>\<Sum>x\<in>A. z x * f x\<bar> \<le> (\<Sum>x\<in>A. \<bar>z x\<bar>) * R"
proof -
  let ?a = "\<lambda>x. max 0 (z x)"
  let ?b = "\<lambda>x. max 0 (-z x)"
  have p: "\<bar>\<Sum>x\<in>A. ?a x * f x\<bar> \<le> sum ?a A * R"
    by (rule positive_part_bound[OF fin _ plus order_refl]) simp
  have m: "\<bar>\<Sum>x\<in>A. ?b x * f x\<bar> \<le> sum ?b A * R"
    by (rule positive_part_bound[OF fin _ minus order_refl]) simp
  have split: "(\<Sum>x\<in>A. z x * f x) = (\<Sum>x\<in>A. ?a x * f x) - (\<Sum>x\<in>A. ?b x * f x)"
    unfolding sum_subtractf[symmetric] by (rule sum.cong[OF refl]) (simp add: max_def)
  have norm: "(\<Sum>x\<in>A. \<bar>z x\<bar>) = sum ?a A + sum ?b A"
    unfolding sum.distrib[symmetric] by (rule sum.cong[OF refl]) (simp add: max_def abs_if)
  show ?thesis unfolding split norm distrib_right using p m by linarith
qed

lemma square_sum:
  fixes v :: "'a \<Rightarrow> real"
  assumes fin: "finite A"
  shows "(\<Sum>x\<in>A. \<bar>v x\<bar>)^2 \<le> real (card A) * (\<Sum>x\<in>A. (v x)^2)"
proof -
  have one: "\<And>x y. \<bar>v x\<bar> * \<bar>v y\<bar> \<le> ((v x)^2 + (v y)^2) / 2"
  proof -
    fix x y
    have "0 \<le> (\<bar>v x\<bar>-\<bar>v y\<bar>)^2" by simp
    then show "\<bar>v x\<bar> * \<bar>v y\<bar> \<le> ((v x)^2+(v y)^2)/2"
      by (simp only: power2_diff power2_abs, argo)
  qed
  have "(\<Sum>x\<in>A. \<bar>v x\<bar>)^2 = (\<Sum>x\<in>A. \<Sum>y\<in>A. \<bar>v x\<bar> * \<bar>v y\<bar>)"
    by (simp add: power2_eq_square sum_distrib_left sum_distrib_right mult.commute)
  also have "\<dots> \<le> (\<Sum>x\<in>A. \<Sum>y\<in>A. ((v x)^2 + (v y)^2) / 2)"
    by (intro sum_mono one)
  also have "\<dots> = real (card A) * (\<Sum>x\<in>A. (v x)^2)"
    by (simp only: sum_divide_distrib[symmetric] sum.distrib sum_constant sum_distrib_left[symmetric]) simp
  finally show ?thesis .
qed

theorem matrix_bound:
  fixes v :: "'a \<Rightarrow> real" and t :: "'b \<Rightarrow> 'a \<Rightarrow> real" and M R :: real
  assumes fa: "finite A" and fb: "finite B" and nn: "0 \<le> R"
    and unit: "(\<Sum>x\<in>A. (v x)^2) = 1"
    and stretch: "M^2 \<le> (\<Sum>i\<in>B. (\<Sum>x\<in>A. v x * t i x)^2)"
    and pos: "\<And>i. i\<in>B \<Longrightarrow> bounded_lists A (t i) (\<lambda>x. max 0 (v x)) R"
    and neg: "\<And>i. i\<in>B \<Longrightarrow> bounded_lists A (t i) (\<lambda>x. max 0 (-v x)) R"
  shows "M^2 \<le> real (card B) * real (card A) * R^2"
proof -
  let ?q = "\<Sum>x\<in>A. \<bar>v x\<bar>"
  have sq: "?q^2 \<le> real (card A)" using square_sum[OF fa, of v] unit by simp
  have lim: "\<And>i. i\<in>B \<Longrightarrow> (\<Sum>x\<in>A. v x * t i x)^2 \<le> real (card A) * R^2"
  proof -
    fix i assume i: "i\<in>B"
    have p: "\<bar>\<Sum>x\<in>A. v x * t i x\<bar> \<le> ?q * R" by (rule signed_level_bound[OF fa pos[OF i] neg[OF i]])
    have "(\<Sum>x\<in>A. v x * t i x)^2 \<le> (?q * R)^2"
      using power_mono[OF p abs_ge_zero, of 2] by simp
    also have "\<dots> \<le> real (card A) * R^2" unfolding power_mult_distrib by (rule mult_right_mono[OF sq]) simp
    finally show "(\<Sum>x\<in>A. v x * t i x)^2 \<le> real (card A) * R^2" .
  qed
  have "(\<Sum>i\<in>B. (\<Sum>x\<in>A. v x * t i x)^2) \<le> (\<Sum>i\<in>B. real (card A) * R^2)"
    by (rule sum_mono) (rule lim)
  with stretch show ?thesis by (simp add: mult.assoc)
qed

end
