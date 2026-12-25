theory Long_Chains
  imports Countable_Diagrams
begin

section \<open>A recursion with countable proper initial segments\<close>

definition together :: "('s \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> 's set \<Rightarrow> bool" where
  "together R S \<longleftrightarrow> (\<forall>x\<in>S. \<forall>y\<in>S. R x y)"

lemma together_union:
  fixes A :: "'i::linorder \<Rightarrow> 's set"
  assumes init: "together R S"
    and stage: "\<And>i. i \<in> I \<Longrightarrow> together R (A i)"
    and incl: "\<And>i. i \<in> I \<Longrightarrow> S \<subseteq> A i"
    and inc: "\<And>i j. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> i < j \<Longrightarrow> A i \<subseteq> A j"
  shows "together R (S \<union> (\<Union>i\<in>I. A i))"
proof -
  have comp: "\<And>i j. i\<in>I \<Longrightarrow> j\<in>I \<Longrightarrow> A i \<subseteq> A j \<or> A j \<subseteq> A i"
    using inc by (metis linorder_cases subset_refl)
  have both: "\<And>x y i j. i\<in>I \<Longrightarrow> j\<in>I \<Longrightarrow> x\<in>A i \<Longrightarrow> y\<in>A j \<Longrightarrow> R x y"
  proof -
    fix x y i j assume ij: "i\<in>I" "j\<in>I" "x\<in>A i" "y\<in>A j"
    show "R x y" using comp[OF ij(1,2)] stage[OF ij(1)] stage[OF ij(2)] ij(3,4)
      unfolding together_def by blast
  qed
  show ?thesis using init stage incl both unfolding together_def by blast
qed

lemma initial_rec:
  fixes T :: "'i::wellorder \<Rightarrow> 's set \<Rightarrow> 's set"
  shows "\<exists>A. \<forall>i. A i = T i (S \<union> (\<Union>j<i. A j))"
proof -
  let ?R = "{(i,j). i < (j::'i)}"
  let ?F = "\<lambda>A i. T i (S \<union> (\<Union>j<i. A j))"
  let ?A = "wfrec ?R ?F"
  have eq: "\<And>i. ?A i = T i (S \<union> (\<Union>j<i. ?A j))"
  proof -
    fix i
    have cut_eq: "(\<Union>j<i. cut ?A ?R i j) = (\<Union>j<i. ?A j)"
      by (auto simp: cut_def)
    show "?A i = T i (S \<union> (\<Union>j<i. ?A j))"
      by (subst wfrec) (rule wf, simp only: cut_eq)
  qed
  show ?thesis by (intro exI[of _ ?A] allI) (rule eq)
qed

theorem long_chain:
  fixes W :: "'i::wellorder \<Rightarrow> 's set \<Rightarrow> bool"
  assumes small: "\<And>i::'i. countable {..<i}"
    and init: "countable S" "together R S"
    and extend: "\<And>i C. countable C \<Longrightarrow> together R C \<Longrightarrow> S \<subseteq> C \<Longrightarrow>
                  \<exists>U. countable U \<and> together R U \<and> C \<subseteq> U \<and> W i U"
    and upward: "\<And>i C U. W i C \<Longrightarrow> C \<subseteq> U \<Longrightarrow> W i U"
  shows "\<exists>D. together R D \<and> S \<subseteq> D \<and> (\<forall>i. W i D)"
proof -
  let ?P = "\<lambda>i C U. countable U \<and> together R U \<and> C \<subseteq> U \<and> W i U"
  let ?T = "\<lambda>i C. SOME U. ?P i C U"
  obtain A where rec: "\<forall>i. A i = ?T i (S \<union> (\<Union>j<i. A j))" using initial_rec[of ?T S] by (rule exE)
  let ?C = "\<lambda>i. S \<union> (\<Union>j<i. A j)"
  have good: "\<And>i. ?P i (?C i) (A i)"
  proof -
    fix i show "?P i (?C i) (A i)"
    proof (induction i rule: less_induct)
      case (less i)
      have ct: "countable (?C i)" using small[of i] init(1) less
        by (intro countable_Un countable_UN) auto
      have old: "together R (?C i)"
        by (rule together_union[OF init(2)]) (use less in auto)
      have goal: "\<exists>U. ?P i (?C i) U" by (rule extend[OF ct old]) auto
      have eq: "A i = ?T i (?C i)" by (rule spec[OF rec])
      show ?case unfolding eq by (rule someI_ex[OF goal])
    qed
  qed
  let ?D = "S \<union> (\<Union>i\<in>UNIV. A i)"
  have tog: "together R ?D" by (rule together_union[OF init(2)]) (use good in auto)
  have wishes: "\<forall>i. W i ?D"
  proof
    fix i have "W i (A i)" using good[of i] by blast
    then show "W i ?D" by (rule upward) auto
  qed
  show ?thesis by (intro exI[of _ ?D]) (use tog wishes in auto)
qed

end
