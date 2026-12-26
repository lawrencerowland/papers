theory Tight_Sets
  imports Complex_Main
begin

section \<open>Hall's condition with finite neighbourhoods\<close>

definition options_for :: "('a \<Rightarrow> 'b set) \<Rightarrow> 'a set \<Rightarrow> 'b set" where
  "options_for f U = (\<Union>x\<in>U. f x)"

lemma options_iff: "b\<in>options_for f U \<longleftrightarrow> (\<exists>x\<in>U. b\<in>f x)"
  by (simp add: options_for_def)

lemma options_empty [simp]: "options_for f {} = {}" by (simp add: options_for_def)
lemma options_insert [simp]: "options_for f (insert x U) = f x \<union> options_for f U"
  by (auto simp: options_for_def)
lemma options_Un: "options_for f (U\<union>V) = options_for f U \<union> options_for f V"
  by (auto simp: options_for_def)

definition satisfies_hall where
  "satisfies_hall A f \<longleftrightarrow> (\<forall>U\<subseteq>A. finite U \<longrightarrow> card U \<le> card (options_for f U))"

locale finite_options =
  fixes A :: "'a set" and f :: "'a \<Rightarrow> 'b set"
  assumes finite_each: "\<And>x. x\<in>A \<Longrightarrow> finite (f x)"
    and hall: "satisfies_hall A f"
begin

lemma bound:
  "U\<subseteq>A \<Longrightarrow> finite U \<Longrightarrow> card U \<le> card (options_for f U)"
  using hall unfolding satisfies_hall_def by blast

lemma range_finite: "finite U \<Longrightarrow> U\<subseteq>A \<Longrightarrow> finite (options_for f U)"
  unfolding options_for_def by (intro finite_UN_I finite_each) auto

lemma tight_union:
  assumes u: "finite U" "U\<subseteq>A" "card U = card (options_for f U)"
    and v: "finite V" "V\<subseteq>A" "card V = card (options_for f V)"
  shows "card (U\<union>V) = card (options_for f (U\<union>V))"
proof -
  let ?N = "options_for f"
  have le: "card (U\<union>V) \<le> card (?N (U\<union>V))"
    by (rule bound) (auto simp: u v)
  have int: "card (U\<inter>V) \<le> card (?N U \<inter> ?N V)"
  proof -
    have "card (U\<inter>V) \<le> card (?N (U\<inter>V))" by (rule bound) (use u in auto)
    also have "\<dots> \<le> card (?N U \<inter> ?N V)"
      by (rule card_mono) (auto simp: options_iff range_finite[OF u(1,2)])
    finally show ?thesis .
  qed
  show ?thesis using le int card_Un_Int[OF u(1) v(1)] u(3) v(3)
    card_Un_Int[OF range_finite[OF u(1,2)] range_finite[OF v(1,2)]] unfolding options_Un by linarith
qed

end

end
