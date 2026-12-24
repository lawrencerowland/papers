theory Dyadic_Quotes
  imports Weyl_Representation
begin

section \<open>Coding real edge prices by integers\<close>

definition approx_units :: "real \<Rightarrow> nat \<Rightarrow> nat" where
  "approx_units q n = (if n=0 then 0 else nat (floor (q * (2::real)^n)))"

definition dyad :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "dyad n m = real m / (2::real)^n"

lemma rate_dyad: "rate n z = dyad n (units n z)"
  by (simp add: dyad_def rate_def)

lemma dyadic_approximation:
  fixes q :: real
  assumes lo: "0 \<le> q" and hi: "q \<le> 1"
  shows "q - (1/2)^n \<le> dyad n (approx_units q n) \<and> dyad n (approx_units q n) \<le> q"
proof (cases "n=0")
  case True
  show ?thesis using lo hi by (simp add: True dyad_def approx_units_def)
next
  case False
  let ?x = "q * (2::real)^n"
  have nonneg: "0 \<le> ?x" by (rule mult_nonneg_nonneg[OF lo]) simp
  have form: "dyad n (approx_units q n) = of_int (floor ?x) / (2::real)^n"
    unfolding dyad_def approx_units_def by (simp add: False nonneg)
  have round: "?x-1 \<le> of_int (floor ?x)"
    using floor_eq_iff[where x="?x" and a="floor ?x"] by simp
  have eq: "(q - (1/2)^n) * (2::real)^n = ?x-1"
    by (simp add: algebra_simps power_divide)
  show ?thesis unfolding form
    by (simp add: le_divide_eq divide_le_eq eq round)
qed

definition consistent :: "ticket \<Rightarrow> bool" where
  "consistent z \<longleftrightarrow> (\<forall>i j. rate i z \<le> rate j z + (1/2)^j)"

lemma quotes_consistent: "quotes z q \<Longrightarrow> consistent z"
  unfolding quotes_def consistent_def
  by (intro allI, rule order_trans[where y=q]) (auto simp: diff_le_eq)

lemma consistent_quotes:
  assumes ok: "consistent z"
  obtains q where "quotes z q"
proof -
  let ?S = "range (\<lambda>n. rate n z)"
  have up: "\<And>v. v \<in> ?S \<Longrightarrow> v \<le> rate n z + (1/2)^n" for n
    using ok unfolding consistent_def by auto
  have bdd: "bdd_above ?S"
    by (rule bdd_aboveI[of _ "rate 0 z + (1/2)^0"]) (rule up)
  have lo: "rate n z \<le> Sup ?S" for n by (rule cSup_upper[OF _ bdd]) auto
  have hi: "Sup ?S \<le> rate n z + (1/2)^n" for n by (rule cSup_least) (simp, rule up)
  show thesis by (rule that[of "Sup ?S"]) (simp add: quotes_def diff_le_eq lo hi)
qed

lemma threshold:
  assumes quote: "quotes z q"
      and ref: "\<And>n. d < rate n z + 2*(1/2)^n"
  shows "d \<le> q"
proof -
  have zero: "((\<lambda>n. ((1/2)::real)^n) \<longlongrightarrow> 0) sequentially" by (rule LIMSEQ_power_zero) simp
  have lim: "((\<lambda>n. rate n z + 2*(1/2)^n) \<longlongrightarrow> q) sequentially"
    using tendsto_add[OF quotes_limit[OF quote] tendsto_mult[OF tendsto_const[where k=2] zero]]
    by simp
  have ev: "eventually (\<lambda>n. d \<le> rate n z + 2*(1/2)^n) sequentially"
    by (rule always_eventually, rule allI, rule less_imp_le, rule ref)
  show ?thesis by (rule tendsto_lowerbound[OF lim ev]) simp
qed

end
