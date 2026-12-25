theory Common_Refinement
  imports Main
begin

section \<open>A diagonal window for countably many eventual requirements\<close>

definition eventually_nat :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "eventually_nat P \<longleftrightarrow> (\<exists>m. \<forall>n\<ge>m. P n)"

lemma eventual_finite:
  assumes all: "\<And>i. i\<in>S \<Longrightarrow> eventually_nat (P i)" and fin: "finite S"
  shows "eventually_nat (\<lambda>n. \<forall>i\<in>S. P i n)"
  using fin all
proof induction
  case empty then show ?case by (simp add: eventually_nat_def)
next
  case (insert i F)
  obtain a where a: "\<forall>n\<ge>a. P i n" using insert.prems[of i] unfolding eventually_nat_def by blast
  have "eventually_nat (\<lambda>n. \<forall>i\<in>F. P i n)" using insert by blast
  then obtain b where b: "\<forall>n\<ge>b. \<forall>i\<in>F. P i n" unfolding eventually_nat_def by blast
  show ?case unfolding eventually_nat_def by (intro exI[of _ "max a b"]) (use a b in auto)
qed

theorem diagonal_window:
  assumes each: "\<And>j. eventually_nat (P j)"
  shows "\<exists>w::nat \<Rightarrow> nat. (\<forall>k. eventually_nat (\<lambda>n. k \<le> w n \<and> P (w n) n))"
proof -
  have "\<forall>j. \<exists>m. \<forall>n\<ge>m. P j n" using each by (simp add: eventually_nat_def)
  then obtain c where c: "\<forall>j. \<forall>n\<ge>c j. P j n" by (rule choice[THEN exE])
  let ?S = "\<lambda>n. {j\<in>{..n}. c j \<le> n}"
  let ?w = "\<lambda>n. Max (?S n)"
  show ?thesis
  proof (intro exI[of _ ?w] allI)
    fix k
    show "eventually_nat (\<lambda>n. k \<le> ?w n \<and> P (?w n) n)"
    proof (unfold eventually_nat_def, intro exI[of _ "max k (c k)"] allI impI)
      fix n assume n: "max k (c k) \<le> n"
      have mem: "k \<in> ?S n" using n by simp
      have fin: "finite (?S n)" by simp
      have nz: "?S n \<noteq> {}" using mem by blast
      have member: "?w n \<in> ?S n" by (rule Max_in[OF fin nz])
      have le: "k \<le> ?w n" by (rule Max_ge[OF fin mem])
      have "P (?w n) n" using member c by auto
      then show "k \<le> ?w n \<and> P (?w n) n" using le by simp
    qed
  qed
qed

section \<open>Sublinear codimension loss\<close>

definition negligible :: "(nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "negligible d \<longleftrightarrow> (\<forall>k. eventually_nat (\<lambda>n. k * d n \<le> n))"

lemma negligible_plus_two:
  assumes "negligible d"
  shows "negligible (\<lambda>n. d n + 2)"
proof (unfold negligible_def, intro allI)
  fix k :: nat
  obtain a where a: "\<forall>n\<ge>a. (2*k)*d n \<le> n" using assms unfolding negligible_def eventually_nat_def by blast
  show "eventually_nat (\<lambda>n. k * (d n + 2) \<le> n)"
  proof (unfold eventually_nat_def, intro exI[of _ "max a (4*k)"] allI impI)
    fix n assume n: "max a (4*k) \<le> n"
    have "(2*k)*d n \<le> n" using a n by auto
    then show "k * (d n + 2) \<le> n" using n by (simp add: algebra_simps; linarith)
  qed
qed

lemma sum_budget:
  fixes a :: "nat \<Rightarrow> nat"
  assumes pos: "0 < j" and k: "k \<le> j"
    and bounds: "\<And>i. i < j \<Longrightarrow> (j*j)*a i \<le> n"
  shows "k * (\<Sum>i<j. a i) \<le> n"
proof -
  have "j * (j * (\<Sum>i<j. a i)) = (\<Sum>i<j. (j*j)*a i)" by (simp add: mult.assoc sum_distrib_left)
  also have "\<dots> \<le> of_nat (card {..<j}) * n" by (rule sum_bounded_above) (simp add: bounds)
  finally have "j * (j * (\<Sum>i<j. a i)) \<le> j * n" by simp
  then have "j * (\<Sum>i<j. a i) \<le> n" using pos by simp
  then show ?thesis using mult_le_mono1[OF k, of "\<Sum>i<j. a i"] by linarith
qed

lemma eventually_both:
  assumes "eventually_nat P" "eventually_nat Q"
  shows "eventually_nat (\<lambda>n. P n \<and> Q n)"
proof -
  obtain a b where a: "\<forall>n\<ge>a. P n" and b: "\<forall>n\<ge>b. Q n" using assms unfolding eventually_nat_def by blast
  show ?thesis unfolding eventually_nat_def by (intro exI[of _ "max a b"]) (use a b in auto)
qed

text \<open>A is the common active set. X i n is a permitted subgroup in
  the ith requirement at column n. The proof needs just a numerical upper
  bound d i n on its codimension and the eventual availability on A.\<close>

theorem common_refinement:
  fixes X :: "nat \<Rightarrow> nat \<Rightarrow> 'g set" and A :: "nat set"
  assumes budget: "\<And>i. negligible (d i)"
    and available: "\<And>i. eventually_nat (\<lambda>n. n\<in>A \<longrightarrow> n\<in>B i)"
  shows "\<exists>w::nat \<Rightarrow> nat. negligible (\<lambda>n. \<Sum>i<w n. d i n) \<and>
    (\<forall>i. eventually_nat (\<lambda>n. n\<in>A \<longrightarrow> n\<in>B i \<and> (\<Inter>j<w n. X j n) \<subseteq> X i n))"
proof -
  let ?P = "\<lambda>j n. \<forall>i<j. (j*j)*d i n \<le> n \<and> (n\<in>A \<longrightarrow> n\<in>B i)"
  have each: "\<And>j. eventually_nat (?P j)"
  proof -
    fix j :: nat
    have e: "\<And>i. eventually_nat (\<lambda>n. (j*j)*d i n \<le> n \<and> (n\<in>A \<longrightarrow> n\<in>B i))"
      by (rule eventually_both[OF _ available]) (use budget in \<open>auto simp: negligible_def\<close>)
    have "eventually_nat (\<lambda>n. \<forall>i\<in>{..<j}. (j*j)*d i n \<le> n \<and> (n\<in>A \<longrightarrow> n\<in>B i))"
      by (rule eventual_finite) (rule e, simp)
    then show "eventually_nat (?P j)" by (simp add: Ball_def)
  qed
  obtain w where w: "\<forall>k. eventually_nat (\<lambda>n. k \<le> w n \<and> ?P (w n) n)"
    using diagonal_window[where P="?P", OF each] by (rule exE)
  have small: "negligible (\<lambda>n. \<Sum>i<w n. d i n)"
  proof (unfold negligible_def, intro allI)
    fix k :: nat
    obtain m where m: "\<forall>n\<ge>m. Suc k \<le> w n \<and> ?P (w n) n"
      using spec[OF w, of "Suc k"] unfolding eventually_nat_def by blast
    show "eventually_nat (\<lambda>n. k * (\<Sum>i<w n. d i n) \<le> n)"
    proof (unfold eventually_nat_def, intro exI[of _ m] allI impI)
      fix n assume le: "m \<le> n"
      have p: "Suc k \<le> w n \<and> ?P (w n) n" using m le by blast
      show "k * (\<Sum>i<w n. d i n) \<le> n" by (rule sum_budget) (use p in auto)
    qed
  qed
  have records: "\<forall>i. eventually_nat (\<lambda>n. n\<in>A \<longrightarrow> n\<in>B i \<and> (\<Inter>j<w n. X j n) \<subseteq> X i n)"
  proof
    fix i :: nat
    obtain m where m: "\<forall>n\<ge>m. Suc i \<le> w n \<and> ?P (w n) n"
      using spec[OF w, of "Suc i"] unfolding eventually_nat_def by blast
    show "eventually_nat (\<lambda>n. n\<in>A \<longrightarrow> n\<in>B i \<and> (\<Inter>j<w n. X j n) \<subseteq> X i n)"
    proof (unfold eventually_nat_def, intro exI[of _ m] allI impI)
      fix n assume le: "m\<le>n" and a: "n\<in>A"
      have p: "i < w n" "?P (w n) n" using m le by auto
      show "n\<in>B i \<and> (\<Inter>j<w n. X j n) \<subseteq> X i n" using p a by auto
    qed
  qed
  show ?thesis using small records by blast
qed

section \<open>Choosing the old action at a limit stage\<close>

text \<open>The predecessor list need not be increasing in ordinal order.
  At n the chosen predecessor must agree with every fixed earlier one
  eventually. After spending one more level there must still be unbounded
  room, in the sense of a limit to infinity.\<close>

theorem limit_predecessor:
  fixes ord :: "nat \<Rightarrow> 'i::linorder" and depth :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes old: "\<And>i j. ord i \<le> ord j \<Longrightarrow> eventually_nat (\<lambda>n. agrees_at i j n)"
    and slack: "\<And>i k. eventually_nat (\<lambda>n. depth i n + k < n)"
  shows "\<exists>a. (\<forall>i. eventually_nat (\<lambda>n. ord i \<le> ord (a n) \<and> agrees_at i (a n) n)) \<and>
    (\<forall>k. eventually_nat (\<lambda>n. Suc (depth (a n) n) + k < n))"
proof -
  have large: "\<forall>j. \<exists>m. \<forall>i\<le>j. ord i \<le> ord m"
  proof
    fix j
    have fin: "finite (ord ` {..j})" by simp
    have nz: "ord ` {..j} \<noteq> {}" by auto
    obtain m where m: "ord m = Max (ord ` {..j})" using Max_in[OF fin nz] by force
    show "\<exists>m. \<forall>i\<le>j. ord i \<le> ord m" by (intro exI[of _ m] allI impI) (simp add: m Max_ge[OF fin])
  qed
  obtain b where b: "\<forall>j. \<forall>i\<le>j. ord i \<le> ord (b j)" using large by (rule choice[THEN exE])
  let ?P = "\<lambda>j n. (\<forall>i\<in>{..j}. agrees_at i (b j) n) \<and> Suc (depth (b j) n) + j < n"
  have each: "\<And>j. eventually_nat (?P j)"
  proof -
    fix j
    have step: "\<And>i. i\<in>{..j} \<Longrightarrow> eventually_nat (\<lambda>n. agrees_at i (b j) n)"
      by (rule old) (use b in auto)
    have part: "eventually_nat (\<lambda>n. \<forall>i\<in>{..j}. agrees_at i (b j) n)"
      by (rule eventual_finite[OF _ finite_atMost]) (rule step, assumption)
    have space: "eventually_nat (\<lambda>n. Suc (depth (b j) n) + j < n)"
      using slack[of "b j" "Suc j"] by simp
    show "eventually_nat (?P j)" by (rule eventually_both[OF part space])
  qed
  obtain w where w: "\<forall>k. eventually_nat (\<lambda>n. k \<le> w n \<and> ?P (w n) n)"
    using diagonal_window[where P="?P", OF each] by (rule exE)
  have agrees: "\<forall>i. eventually_nat (\<lambda>n. ord i \<le> ord (b (w n)) \<and> agrees_at i (b (w n)) n)"
  proof
    fix i
    obtain m where m: "\<forall>n\<ge>m. i \<le> w n \<and> ?P (w n) n" using spec[OF w, of i] unfolding eventually_nat_def by blast
    show "eventually_nat (\<lambda>n. ord i \<le> ord (b (w n)) \<and> agrees_at i (b (w n)) n)"
      unfolding eventually_nat_def by (intro exI[of _ m]) (use b m in auto)
  qed
  have room: "\<forall>k. eventually_nat (\<lambda>n. Suc (depth (b (w n)) n) + k < n)"
  proof
    fix k
    obtain m where m: "\<forall>n\<ge>m. k \<le> w n \<and> ?P (w n) n" using spec[OF w, of k] unfolding eventually_nat_def by blast
    show "eventually_nat (\<lambda>n. Suc (depth (b (w n)) n) + k < n)"
      unfolding eventually_nat_def by (intro exI[of _ m] allI impI)
        (use m in \<open>meson add_left_mono le_less_trans\<close>)
  qed
  show ?thesis by (intro exI[of _ "\<lambda>n. b (w n)"]) (use agrees room in simp)
qed

end
