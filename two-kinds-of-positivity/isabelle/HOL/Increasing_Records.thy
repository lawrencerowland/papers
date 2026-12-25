theory Increasing_Records
  imports Common_Refinement Long_Chains
begin

section \<open>Recursion of the entire record, including restarts\<close>

lemma later_implication:
  assumes ev: "eventually_nat P" and sub: "\<And>n. P n \<Longrightarrow> Q n"
  shows "eventually_nat Q"
  using assms unfolding eventually_nat_def by blast

lemma later_ge: "eventually_nat (\<lambda>n. m\<le>n)"
  unfolding eventually_nat_def by blast

text \<open>States are actions with their recorded vertex sets and depth bounds.
  The state type can be a disjoint union over the different columns.
  The one-column hypothesis is the conclusion of enlarge_action.\<close>

locale records =
  fixes good :: "nat \<Rightarrow> 's \<Rightarrow> bool" and points :: "'s \<Rightarrow> 'v set"
    and init :: "nat \<Rightarrow> 's" and depth :: "'s \<Rightarrow> nat"
    and keeps :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes start: "\<And>n. 2\<le>n \<Longrightarrow> good n (init n)" "\<And>n. depth (init n) = 0"
    and size: "\<And>n s. good n s \<Longrightarrow> countable (points s)"
    and refl: "\<And>s. keeps s s"
    and trans: "\<And>a b c. keeps a b \<Longrightarrow> keeps b c \<Longrightarrow> keeps a c"
    and step: "\<And>n s D. good n s \<Longrightarrow> countable D \<Longrightarrow> Suc (depth s) < n \<Longrightarrow>
       \<exists>t. good n t \<and> points s \<union> D \<subseteq> points t \<and> depth t \<le> Suc (depth s) \<and> keeps s t"
begin

definition admissible where
  "admissible A \<longleftrightarrow> (\<forall>n\<ge>2. good n (A n)) \<and> (\<forall>k. eventually_nat (\<lambda>n. depth (A n) + k < n))"

definition later where
  "later A B \<longleftrightarrow> eventually_nat (\<lambda>n. keeps (A n) (B n))"

lemma initial: "admissible init"
  unfolding admissible_def eventually_nat_def by (auto simp: start, rule_tac x="Suc k" in exI, simp)

lemma next_profile:
  assumes ok: "admissible A" and ct: "\<And>n. 2\<le>n \<Longrightarrow> countable (D n)"
  shows "\<exists>B. admissible B \<and> later A B \<and> (\<forall>n\<ge>2. D n \<subseteq> points (B n))"
proof -
  let ?s = "\<lambda>n. if 2\<le>n \<and> Suc (depth (A n)) < n then A n else init n"
  have possible: "\<forall>n. \<exists>t. 2\<le>n \<longrightarrow>
    (good n t \<and> D n \<subseteq> points t \<and> depth t \<le> Suc (depth (?s n)) \<and> keeps (?s n) t)"
  proof
    fix n
    show "\<exists>t. 2\<le>n \<longrightarrow> (good n t \<and> D n \<subseteq> points t \<and> depth t \<le> Suc (depth (?s n)) \<and> keeps (?s n) t)"
    proof (cases "2\<le>n")
      case True
      have g: "good n (?s n)" using ok True start(1) unfolding admissible_def by simp
      have slack: "Suc (depth (?s n)) < n" using True by (simp add: start split: if_splits)
      show ?thesis using step[OF g ct[OF True] slack] by blast
    next
      case False then show ?thesis by simp
    qed
  qed
  obtain B where b: "\<And>n. 2\<le>n \<Longrightarrow> good n (B n) \<and> D n \<subseteq> points (B n) \<and>
       depth (B n) \<le> Suc (depth (?s n)) \<and> keeps (?s n) (B n)"
    using choice[OF possible] by blast
  have room: "\<And>k. eventually_nat (\<lambda>n. 2\<le>n \<and> Suc (depth (A n)) + k < n)"
  proof -
    fix k :: nat
    have "eventually_nat (\<lambda>n. depth (A n) + Suc k < n)" using ok unfolding admissible_def by blast
    then show "eventually_nat (\<lambda>n. 2\<le>n \<and> Suc (depth (A n)) + k < n)"
      by (rule_tac eventually_both[OF later_ge]) simp
  qed
  have large: "\<And>k. eventually_nat (\<lambda>n. depth (B n) + k < n)"
  proof -
    fix k
    show "eventually_nat (\<lambda>n. depth (B n) + k < n)"
    proof (rule later_implication[OF room[of k]])
      fix n assume h: "2\<le>n \<and> Suc (depth (A n)) + k < n"
      have v: "2\<le>n" "Suc (depth (A n)) < n" using h by auto
      have "depth (B n) \<le> Suc (depth (A n))" using b[OF v(1)] by (simp add: v)
      then show "depth (B n) + k < n" using h by arith
    qed
  qed
  have ext: "later A B" unfolding later_def
  proof (rule later_implication[OF room[of 0]])
    fix n assume h: "2\<le>n \<and> Suc (depth (A n))+0 < n"
    show "keeps (A n) (B n)" using b[OF h[THEN conjunct1]] h by auto
  qed
  have ab: "admissible B" unfolding admissible_def using b large by blast
  show ?thesis using ab ext b by blast
qed

lemma later_trans: "later A B \<Longrightarrow> later B C \<Longrightarrow> later A C"
  unfolding later_def by (drule (1) eventually_both, erule later_implication) (blast intro: trans)

lemma upper_record:
  fixes A :: "'i::linorder \<Rightarrow> nat \<Rightarrow> 's"
  assumes ct: "countable I" and ok: "\<And>i. i\<in>I \<Longrightarrow> admissible (A i)"
    and lo: "\<And>i j. i\<in>I \<Longrightarrow> j\<in>I \<Longrightarrow> i<j \<Longrightarrow> later (A i) (A j)"
  shows "\<exists>B. admissible B \<and> (\<forall>i\<in>I. later (A i) B)"
proof (cases "I={}")
  case True then show ?thesis using initial by blast
next
  case False
  let ?e = "from_nat_into I"
  let ?l = "\<lambda>i n. depth (A (?e i) n)"
  let ?k = "\<lambda>i j n. keeps (A (?e i) n) (A (?e j) n)"
  have e: "\<And>i. ?e i \<in> I" by (rule from_nat_into[OF False])
  have good': "\<And>i. admissible (A (?e i))" by (rule ok[OF e])
  have old: "\<And>i j. ?e i \<le> ?e j \<Longrightarrow> eventually_nat (?k i j)"
  proof -
    fix i j assume before: "?e i \<le> ?e j"
    show "eventually_nat (?k i j)"
    proof (cases "?e i = ?e j")
      case True then show ?thesis unfolding eventually_nat_def using refl by auto
    next
      case False
      have "?e i < ?e j" using before False by simp
      then show ?thesis using lo[OF e[of i] e[of j]] unfolding later_def by simp
    qed
  qed
  have free: "\<And>i k. eventually_nat (\<lambda>n. ?l i n + k < n)"
    using good' unfolding admissible_def by blast
  obtain a where a: "\<forall>i. eventually_nat (\<lambda>n. ?e i \<le> ?e (a n) \<and> ?k i (a n) n)"
    "\<forall>k. eventually_nat (\<lambda>n. Suc (?l (a n) n) + k < n)"
    using limit_predecessor[where ord="?e" and depth="?l" and agrees_at="?k", OF old free] by blast
  let ?B = "\<lambda>n. A (?e (a n)) n"
  have g: "\<And>n. 2\<le>n \<Longrightarrow> good n (?B n)" using ok[OF e] unfolding admissible_def by blast
  have sl: "\<And>k. eventually_nat (\<lambda>n. depth (?B n) + k < n)"
    proof -
    fix k :: nat
    show "eventually_nat (\<lambda>n. depth (?B n) + k < n)"
      by (rule later_implication[OF spec[OF a(2), of k]]) simp
  qed
  have valid: "admissible ?B" using g sl unfolding admissible_def by blast
  have ext: "\<And>i. i\<in>I \<Longrightarrow> later (A i) ?B"
  proof -
    fix i assume i: "i\<in>I"
    obtain j where j: "?e j=i" using from_nat_into_surj[OF ct i] by blast
    show "later (A i) ?B" unfolding later_def
      by (rule later_implication[OF spec[OF a(1), of j]]) (simp add: j)
  qed
  show ?thesis by (intro exI[of _ ?B] conjI valid ballI ext) assumption
qed

definition extends_record where
  "extends_record A B \<longleftrightarrow> later A B \<and> (\<forall>n\<ge>2. points (A n) \<subseteq> points (B n))"

definition meets where
  "meets D B \<longleftrightarrow> (\<forall>n\<ge>2. D n \<subseteq> points (B n))"

lemma stage:
  fixes A :: "'i::linorder \<Rightarrow> nat \<Rightarrow> 's"
  assumes ct: "countable I" and ok: "\<And>i. i\<in>I \<Longrightarrow> admissible (A i)"
    and lo: "\<And>i j. i\<in>I \<Longrightarrow> j\<in>I \<Longrightarrow> i<j \<Longrightarrow> extends_record (A i) (A j)"
    and need: "\<And>n. 2\<le>n \<Longrightarrow> countable (D n)"
  shows "\<exists>B. admissible B \<and> meets D B \<and> (\<forall>i\<in>I. extends_record (A i) B)"
proof -
  have lt: "\<And>i j. i\<in>I \<Longrightarrow> j\<in>I \<Longrightarrow> i<j \<Longrightarrow> later (A i) (A j)"
    using lo unfolding extends_record_def by blast
  obtain U where u: "admissible U" "\<forall>i\<in>I. later (A i) U" using upper_record[where A=A, OF ct ok lt] by blast
  let ?X = "\<lambda>n. D n \<union> (\<Union>i\<in>I. points (A i n))"
  have large: "\<And>n. 2\<le>n \<Longrightarrow> countable (?X n)"
  proof -
    fix n :: nat assume n: "2\<le>n"
    have "\<And>i. i\<in>I \<Longrightarrow> good n (A i n)" using ok n unfolding admissible_def by blast
    then have "countable (\<Union>i\<in>I. points (A i n))" by (intro countable_UN[OF ct] size) auto
    then show "countable (?X n)" using need[OF n] by auto
  qed
  obtain B where b: "admissible B" "later U B" "\<forall>n\<ge>2. ?X n \<subseteq> points (B n)"
    using next_profile[where D="?X", OF u(1) large] by blast
  have m: "meets D B" using b(3) unfolding meets_def by blast
  have e: "\<forall>i\<in>I. extends_record (A i) B" unfolding extends_record_def
    using u(2) b(2,3) by (blast intro: later_trans)
  show ?thesis using b(1) m e by blast
qed

theorem record_sequence:
  fixes D :: "'i::wellorder \<Rightarrow> nat \<Rightarrow> 'v set"
  assumes small: "\<And>i::'i. countable {..<i}"
    and demand: "\<And>i n. 2\<le>n \<Longrightarrow> countable (D i n)"
  shows "\<exists>A. \<forall>i. admissible (A i) \<and> meets (D i) (A i) \<and> (\<forall>j<i. extends_record (A j) (A i))"
proof -
  let ?R = "{(i,j). i < (j::'i)}"
  let ?P = "\<lambda>i A B. admissible B \<and> meets (D i) B \<and> (\<forall>j<i. extends_record (A j) B)"
  let ?F = "\<lambda>A i. SOME B. ?P i A B"
  let ?A = "wfrec ?R ?F"
  have eq: "\<And>i. ?A i = ?F ?A i"
  proof -
    fix i :: 'i
    have p: "\<And>B. ?P i (cut ?A ?R i) B = ?P i ?A B" by (simp add: cut_def)
    show "?A i = ?F ?A i" by (subst wfrec) (rule wf, simp only: p)
  qed
  have result: "\<And>i. ?P i ?A (?A i)"
  proof -
    fix i :: 'i
    show "?P i ?A (?A i)"
    proof (induction i rule: less_induct)
      case (less i)
      have ok: "\<And>j. j\<in>{..<i} \<Longrightarrow> admissible (?A j)" using less by auto
      have lo: "\<And>j k. j\<in>{..<i} \<Longrightarrow> k\<in>{..<i} \<Longrightarrow> j<k \<Longrightarrow> extends_record (?A j) (?A k)" using less by auto
      have exist: "\<exists>B. ?P i ?A B" using stage[where A="?A" and D="D i", OF small[of i] ok lo demand] by (simp add: Ball_def)
      have h: "?P i ?A (?F ?A i)" by (rule someI_ex[OF exist])
      show ?case by (rule subst[where P="\<lambda>u. ?P i ?A u", OF eq[of i, symmetric] h])
    qed
  qed
  show ?thesis by (rule exI[of _ ?A], rule allI, rule result)
qed

end
end
