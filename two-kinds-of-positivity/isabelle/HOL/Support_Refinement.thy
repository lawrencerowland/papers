theory Support_Refinement
  imports Increasing_Records
begin

section \<open>Literal containment and eventual agreement serve different purposes\<close>

text \<open>The nth translation is encoded by a letter, with an identity letter
  at each column. The states include the action prescribed on each record.
  The argument below concerns simultaneous support for a list of names
  already in the ground universe.\<close>

locale support_records =
  fixes at_stage :: "'i::linorder \<Rightarrow> nat \<Rightarrow> 's"
    and realises :: "'g \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> bool"
    and top :: "'g \<Rightarrow> nat \<Rightarrow> 'x" and identity :: "nat \<Rightarrow> 'x"
    and keeps :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and allowed :: "(nat \<Rightarrow> 'x set) set"
  assumes common_index: "\<And>a::nat \<Rightarrow> 'i. \<exists>i. \<forall>m. a m \<le> i"
    and agreement: "\<And>i j. i\<le>j \<Longrightarrow> eventually_nat (\<lambda>n. keeps (at_stage i n) (at_stage j n))"
    and inherited: "\<And>i j g n. i\<le>j \<Longrightarrow> keeps (at_stage i n) (at_stage j n) \<Longrightarrow>
        realises g n (at_stage j n) \<Longrightarrow> realises g n (at_stage i n)"
    and inclusion: "\<And>i j g n. i\<le>j \<Longrightarrow> top g n = identity n \<Longrightarrow>
        realises g n (at_stage j n) \<Longrightarrow> realises g n (at_stage i n)"
    and unit: "\<And>B n. B\<in>allowed \<Longrightarrow> identity n \<in> B n"
    and refinement: "\<And>B::nat \<Rightarrow> nat \<Rightarrow> 'x set. (\<And>m. B m\<in>allowed) \<Longrightarrow>
        \<exists>C\<in>allowed. \<forall>m. eventually_nat (\<lambda>n. C n \<subseteq> B m n)"
begin

definition motions where
  "motions i b B = {g. \<forall>n\<ge>2. realises g n (at_stage i n) \<and>
       (if n\<le>b then top g n = identity n else top g n \<in> B n)}"

lemma restrict_early:
  assumes b: "b\<le>d" and B: "B\<in>allowed" and sub: "\<And>n. d<n \<Longrightarrow> C n \<subseteq> B n"
  shows "motions i d C \<subseteq> motions i b B"
  using b unit[OF B] sub unfolding motions_def by (auto split: if_splits) (metis not_le subsetD)

lemma compare:
  assumes age: "i\<le>j" and B: "B\<in>allowed" and ev: "eventually_nat (\<lambda>n. C n \<subseteq> B n)"
  shows "\<exists>d. b\<le>d \<and> motions j d C \<subseteq> motions i b B"
proof -
  obtain a where a: "\<forall>n\<ge>a. keeps (at_stage i n) (at_stage j n) \<and> C n \<subseteq> B n"
    using eventually_both[OF agreement[OF age] ev] unfolding eventually_nat_def by blast
  let ?d = "max a b"
  have "motions j ?d C \<subseteq> motions i b B"
  proof
    fix g assume g: "g\<in>motions j ?d C"
    show "g\<in>motions i b B"
    proof (unfold motions_def, intro CollectI allI impI)
      fix n :: nat assume n: "2\<le>n"
      have cur: "realises g n (at_stage j n)"
        "if n\<le>?d then top g n=identity n else top g n\<in>C n"
        using g n unfolding motions_def by blast+
      show "realises g n (at_stage i n) \<and> (if n\<le>b then top g n=identity n else top g n\<in>B n)"
      proof (cases "n\<le>?d")
        case True
        have id: "top g n=identity n" using cur(2) True by simp
        show ?thesis using inclusion[OF age id cur(1)] id unit[OF B, of n] by simp
      next
        case False
        have keep: "keeps (at_stage i n) (at_stage j n)" and sub: "C n\<subseteq>B n" using a False by auto
        have here: "top g n\<in>C n" using cur(2) False by simp
        show ?thesis using inherited[OF age keep cur(1)] subsetD[OF sub here] False by auto
      qed
    qed
  qed
  then show ?thesis by (intro exI[of _ ?d]) auto
qed

theorem common_support:
  fixes a :: "nat \<Rightarrow> 'i" and b :: "nat \<Rightarrow> nat"
  assumes B: "\<And>m. B m\<in>allowed"
  shows "\<exists>i C d. C\<in>allowed \<and> (\<forall>m. a m \<le> i \<and> b m \<le> d m \<and> motions i (d m) C \<subseteq> motions (a m) (b m) (B m))"
proof -
  obtain i where i: "\<forall>m. a m \<le> i" using common_index[of a] by blast
  obtain C where c: "C\<in>allowed" "\<forall>m. eventually_nat (\<lambda>n. C n \<subseteq> B m n)"
    using refinement[where B=B, OF B] by blast
  have "\<forall>m. \<exists>e. b m \<le> e \<and> motions i e C \<subseteq> motions (a m) (b m) (B m)"
  proof
    fix m show "\<exists>e. b m \<le> e \<and> motions i e C \<subseteq> motions (a m) (b m) (B m)"
      by (rule compare[OF spec[OF i] B spec[OF c(2)]])
  qed
  then obtain d where d: "\<forall>m. b m \<le> d m \<and> motions i (d m) C \<subseteq> motions (a m) (b m) (B m)"
    by (rule choice[THEN exE])
  show ?thesis by (intro exI[of _ i] exI[of _ C] exI[of _ d] conjI c(1)) (use d i in blast)
qed

end
end
