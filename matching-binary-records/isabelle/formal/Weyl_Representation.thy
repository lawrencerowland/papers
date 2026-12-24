theory Weyl_Representation
  imports Uniform_Translation
begin

section \<open>The deterministic representation theorem\<close>

definition unit_pseudometric :: "(vertex \<Rightarrow> vertex \<Rightarrow> real) \<Rightarrow> bool" where
  "unit_pseudometric d \<longleftrightarrow>
     (\<forall>x y. 0 \<le> d x y \<and> d x y \<le> 1) \<and> (\<forall>x. d x x = 0) \<and>
     (\<forall>x y. d x y = d y x) \<and> (\<forall>x y z. d x z \<le> d x y + d y z)"

definition quotes :: "ticket \<Rightarrow> real \<Rightarrow> bool" where
  "quotes z q \<longleftrightarrow> (\<forall>n. q - (1/2)^n \<le> rate n z \<and> rate n z \<le> q)"

definition presents :: "(vertex \<Rightarrow> vertex \<Rightarrow> real) \<Rightarrow> ticket set \<Rightarrow> bool" where
  "presents d F \<longleftrightarrow> closed_by_prefix F \<and>
      (\<forall>z\<in>F. \<exists>q. quotes z q \<and> d (source z) (target z) \<le> q) \<and>
      (\<forall>x y. \<exists>z\<in>F. source z=x \<and> target z=y \<and> quotes z (d x y))"

abbreviation represents :: "(vertex \<Rightarrow> vertex \<Rightarrow> real) \<Rightarrow> ticket set \<Rightarrow>
    (nat \<Rightarrow> (nat \<times> place) option) \<Rightarrow> bool" where
  "represents d F W \<equiv> schedule.faithful d front front
       (\<lambda>n t. front n (source t)) (\<lambda>n t. front n (target t))
       (places F) decode (\<lambda>_. to_nat) W (\<lambda>n. 2^n) units"

lemma quotes_limit:
  assumes q: "quotes z r"
  shows "((\<lambda>n. rate n z) \<longlongrightarrow> r) sequentially"
proof (rule tendsto_sandwich[where f="\<lambda>n. r - (1/2)^n" and h="\<lambda>_. r"])
  show "eventually (\<lambda>n. r - (1/2)^n \<le> rate n z) sequentially"
    by (rule always_eventually) (use q in \<open>unfold quotes_def, blast\<close>)
  show "eventually (\<lambda>n. rate n z \<le> r) sequentially"
    by (rule always_eventually) (use q in \<open>unfold quotes_def, blast\<close>)
  have cv: "((\<lambda>n. ((1/2)::real)^n) \<longlongrightarrow> 0) sequentially" by (rule LIMSEQ_power_zero) simp
  show "((\<lambda>n. r - (1/2)^n) \<longlongrightarrow> r) sequentially"
    using tendsto_diff[OF tendsto_const[where k=r] cv] by simp
  show "((\<lambda>_. r) \<longlongrightarrow> r) sequentially" by simp
qed

lemma correct_branches:
  assumes d: "unit_pseudometric d" and code: "presents d F"
  shows "closed_prices d F"
proof
  show "\<And>x y. 0 \<le> d x y" using d unfolding unit_pseudometric_def by blast
  show "\<And>x. d x x = 0" using d unfolding unit_pseudometric_def by blast
  show "\<And>x y. d x y = d y x" using d unfolding unit_pseudometric_def by blast
  show "\<And>x y z. d x z \<le> d x y + d y z" using d unfolding unit_pseudometric_def by blast
  show "closed_by_prefix F" using code unfolding presents_def by blast
  fix z
  assume z: "z \<in> F"
  obtain q where q: "quotes z q" and p: "d (source z) (target z) \<le> q"
    using z code unfolding presents_def by blast
  show "\<exists>q. ((\<lambda>n. rate n z) \<longlongrightarrow> q) sequentially \<and> d (source z) (target z) \<le> q"
    by (rule exI[of _ q], rule conjI[OF quotes_limit[OF q] p])
qed

theorem binary_representation:
  assumes d: "unit_pseudometric d" and code: "presents d F"
  shows "\<exists>W. installed d F W \<and> represents d F W"
proof -
  interpret C: closed_prices d F by (rule correct_branches[OF d code])
  obtain W where good: "installed d F W" using C.install by blast
  interpret B: schedule d front "\<lambda>n. front n ` F" front
       "\<lambda>n t. front n (source t)" "\<lambda>n t. front n (target t)" rate
       "places F" decode "\<lambda>_. to_nat" W "\<lambda>n. 2^n" units by (rule good)
  have unit: "\<And>x y. d x y \<le> 1" using d unfolding unit_pseudometric_def by blast
  have "represents d F W"
  proof (unfold B.faithful_def, rule conjI)
    show "\<forall>x y U V M. B.legal U \<longrightarrow> B.legal V \<longrightarrow> B.record_bound x U y V UNIV M \<longrightarrow> d x y \<le> M"
      by (intro allI impI, rule B.all_pairs_lower[OF unit], assumption+)
    show "\<forall>x y A. finite A \<longrightarrow> (\<exists>e. B.optimal_flip x y A e)"
    proof (intro allI impI)
      fix x y and A :: "(nat \<times> place set) set"
      assume f: "finite A"
      obtain z where z: "z \<in> F" "source z=x" "target z=y" "quotes z (d x y)"
        using code unfolding presents_def by blast
      show "\<exists>e. B.optimal_flip x y A e"
      proof (rule B.compatible_translation[where b="\<lambda>n. front n z"])
        show "\<And>n. front n z \<in> front n ` F" using z(1) by auto
        show "\<And>n. front n (front (Suc n) z) = front n z" by simp
        show "\<And>n. front n (source (front n z)) = front n x" by (simp add: z)
        show "\<And>n. front n (target (front n z)) = front n y" by (simp add: z)
        show "\<And>n. rate n (front n z) \<le> d x y" using z(4) unfolding quotes_def by simp
        show "finite A" by (rule f)
      qed
    qed
  qed
  then show ?thesis by (rule_tac x=W in exI) (rule conjI[OF good])
qed

end
