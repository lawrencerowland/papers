theory Two_Restrictions
  imports Main
begin

section \<open>Diagonal thinning of a sequence of finite restrictions\<close>

locale requirements =
  fixes R :: "nat \<Rightarrow> nat \<Rightarrow> 'a" and full :: "nat \<Rightarrow> 'a" and d :: "nat \<Rightarrow> nat"
  assumes local_fin: "\<And>n. finite (range (\<lambda>i. R i n))"
    and support: "\<And>i n. d i < n \<Longrightarrow> R i n = full n"
begin

lemma constant_part:
  assumes inf: "infinite S"
  shows "\<exists>T\<subseteq>S. infinite T \<and> (\<forall>i\<in>T. \<forall>j\<in>T. \<forall>n<k. R i n = R j n)"
  using inf
proof (induction k)
  case 0 then show ?case by auto
next
  case (Suc k)
  obtain T where t: "T\<subseteq>S" "infinite T" "\<forall>i\<in>T. \<forall>j\<in>T. \<forall>n<k. R i n = R j n"
    using Suc.IH Suc.prems by blast
  have ft: "finite ((\<lambda>i. R i k) ` T)" by (rule finite_subset[OF image_subsetI local_fin]) auto
  obtain b where b: "infinite {i\<in>T. R i k = R b k}"
    using pigeonhole_infinite[OF t(2) ft] by blast
  show ?case by (intro exI[of _ "{i\<in>T. R i k = R b k}"]) (use t b in \<open>auto simp: less_Suc_eq\<close>)
qed

lemma after_one:
  "\<exists>a::nat \<Rightarrow> nat. strict_mono a \<and> (\<forall>i j k n. i<j \<longrightarrow> i<k \<longrightarrow> n \<le> d (a i) \<longrightarrow> R (a j) n = R (a k) n)"
proof -
  let ?m = "\<lambda>S. SOME i::nat. i\<in>S"
  let ?Q = "\<lambda>(_::nat) S T. T \<subseteq> S - {..?m S} \<and> (\<forall>i\<in>T. \<forall>j\<in>T. \<forall>n<Suc (d (?m S)). R i n = R j n)"
  have "\<exists>F. \<forall>k. infinite (F k) \<and> ?Q k (F k) (F (Suc k))"
  proof (rule dependent_nat_choice[where P="\<lambda>k S. infinite S" and Q="?Q"])
    show "\<exists>x::nat set. infinite x" by (intro exI[of _ UNIV]) simp
  next
    fix S :: "nat set" and k :: nat assume "infinite S"
    then have rem: "infinite (S - {..?m S})" by (simp add: Diff_infinite_finite)
    show "\<exists>T. infinite T \<and> ?Q k S T"
      using constant_part[OF rem, of "Suc (d (?m S))"] by blast
  qed
  then obtain F where all: "\<forall>k. infinite (F k) \<and> ?Q k (F k) (F (Suc k))" by (rule exE)
  have step: "\<And>k. ?Q k (F k) (F (Suc k))" by (rule conjunct2[OF spec[OF all]])
  let ?a = "\<lambda>k. ?m (F k)"
  have in_F: "\<And>k. ?a k \<in> F k"
  proof -
    fix k have "infinite (F k)" using all by blast
    then have "\<exists>i. i\<in>F k" by (metis finite.emptyI equals0I)
    then show "?a k\<in>F k" by (rule someI_ex)
  qed
  have strict: "strict_mono ?a" unfolding strict_mono_Suc_iff
  proof
    fix k
    have "?a (Suc k) \<in> F k - {..?a k}" using step[of k] in_F[of "Suc k"] by blast
    then show "?a k < ?a (Suc k)" by simp
  qed
  have down: "\<And>k m. k\<le>m \<Longrightarrow> F m \<subseteq> F k"
  proof -
    fix k m :: nat assume "k\<le>m"
    then show "F m \<subseteq> F k"
    proof (induction m rule: nat_induct_at_least)
      case base show ?case by simp
    next
      case (Suc m) then show ?case using step[of m] by blast
    qed
  qed
  have later: "\<And>i j. i<j \<Longrightarrow> ?a j \<in> F (Suc i)" using down in_F by (meson Suc_leI subsetD)
  have eq: "\<And>i j k n. i<j \<Longrightarrow> i<k \<Longrightarrow> n \<le> d (?a i) \<Longrightarrow> R (?a j) n = R (?a k) n"
  proof -
    fix i j k n :: nat assume ij: "i<j" "i<k" "n\<le>d (?a i)"
    have q: "\<forall>u\<in>F (Suc i). \<forall>v\<in>F (Suc i). \<forall>n<Suc (d (?a i)). R u n = R v n"
      by (rule conjunct2[OF step])
    have e: "\<forall>t<Suc (d (?a i)). R (?a j) t = R (?a k) t"
      by (rule bspec[OF bspec[OF q later[OF ij(1)]] later[OF ij(2)]])
    show "R (?a j) n = R (?a k) n" by (rule spec[OF e, THEN mp]) (simp only: less_Suc_eq_le ij)
  qed
  show ?thesis by (intro exI[of _ ?a] conjI strict allI impI, rule eq, assumption+)
qed

theorem at_most_two:
  "\<exists>a::nat \<Rightarrow> nat. strict_mono a \<and> (\<forall>n. \<exists>u v. \<forall>i. R (a i) n \<in> {full n,u,v})"
proof -
  obtain a :: "nat \<Rightarrow> nat" where p0: "strict_mono a \<and>
      (\<forall>i j k n. i<j \<longrightarrow> i<k \<longrightarrow> n \<le> d (a i) \<longrightarrow> R (a j) n = R (a k) n)"
    using after_one by (rule exE)
  note strict = conjunct1[OF p0]
  note eq = conjunct2[OF p0, rule_format]
  have good: "\<forall>n. \<exists>u v. \<forall>i. R (a i) n \<in> {full n,u,v}"
  proof
    fix n show "\<exists>u v. \<forall>i. R (a i) n \<in> {full n,u,v}"
    proof (cases "\<exists>j. n \<le> d (a j)")
      case False
      have "\<And>i. R (a i) n = full n" by (rule support) (use False in \<open>meson not_le\<close>)
      then show ?thesis by simp
    next
      case True
      let ?j = "LEAST j. n \<le> d (a j)"
      have meet: "n \<le> d (a ?j)" by (rule LeastI_ex[OF True])
      have early: "\<And>i. i < ?j \<Longrightarrow> R (a i) n = full n"
        by (rule support) (meson not_less_Least not_le)
      have late: "\<And>i. ?j < i \<Longrightarrow> R (a i) n = R (a (Suc ?j)) n"
        by (rule eq[where i="?j"]) (simp_all add: meet)
      have all: "\<forall>i. R (a i) n \<in> {full n,R (a ?j) n,R (a (Suc ?j)) n}"
      proof
        fix i show "R (a i) n \<in> {full n,R (a ?j) n,R (a (Suc ?j)) n}"
          by (cases i ?j rule: linorder_cases) (auto intro: early late)
      qed
      then show ?thesis by blast
    qed
  qed
  show ?thesis using strict good by blast
qed

end
section \<open>Why one exceptional restriction cannot suffice in general\<close>

definition test_row :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "test_row i n = (if i<n then 0 else if i=n then 1 else 2)"

lemma test_satisfies: "requirements test_row (\<lambda>_. 0) id"
proof
  fix n have "range (\<lambda>i. test_row i n) \<subseteq> {0,1,2}" by (auto simp: test_row_def)
  then show "finite (range (\<lambda>i. test_row i n))" by (rule finite_subset) auto
next
  show "\<And>i n. id i < n \<Longrightarrow> test_row i n = 0" by (simp add: test_row_def)
qed

lemma two_can_be_needed:
  assumes "strict_mono a"
  shows "\<not> (\<forall>n. \<exists>u. \<forall>i::nat. test_row (a i) n \<in> {0,u})"
proof
  assume all: "\<forall>n. \<exists>u. \<forall>i::nat. test_row (a i) n \<in> {0,u}"
  obtain u where u: "\<forall>i. test_row (a i) (a 0) \<in> {0,u}" using all by blast
  have less: "a 0 < a (Suc 0)" using assms by (simp add: strict_mono_Suc_iff)
  have "1=u" using spec[OF u, of 0] by (simp add: test_row_def)
  moreover have "2=u" using spec[OF u, of "Suc 0"] less by (simp add: test_row_def)
  ultimately show False by simp
qed

end
