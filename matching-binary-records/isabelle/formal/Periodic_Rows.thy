theory Periodic_Rows
  imports Weyl_Windows
begin

section \<open>The exact discrepancy on a periodic row\<close>

lemma periodic_hits:
  assumes period: "\<And>s. P (s+d) = P s"
  shows "hits P s d = hits P 0 d"
proof (induction s)
  case 0
  show ?case by simp
next
  case (Suc s)
  have one: "hits P t 1 = (if P t then 1 else 0)" for t by (simp add: hits_def)
  have "hits P s (d+1) = hits P s (1+d)" by simp
  then have "hits P s d + hits P (s+d) 1 = hits P s 1 + hits P (s+1) d"
    unfolding hits_add .
  then show ?case unfolding one period by (simp add: Suc add.commute)
qed

lemma periodic_multiple:
  assumes period: "\<And>s. P (s+d) = P s"
  shows "hits P 0 (d*k) = hits P 0 d * k"
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  have eq: "d * Suc k = d*k + d" by simp
  have "hits P 0 (d * Suc k) = hits P 0 (d*k) + hits P (0+d*k) d"
    by (simp only: eq hits_add)
  then show ?case using Suc periodic_hits[where P=P and d=d, OF period, of "0+d*k"] by simp
qed

lemma periodic_rate:
  assumes d: "0 < d" and period: "\<And>s. P (s+d) = P s"
  shows "weyl_le P M \<longleftrightarrow> real (hits P 0 d) / real d \<le> M"
proof
  assume low: "weyl_le P M"
  show "real (hits P 0 d) / real d \<le> M"
  proof (rule ccontr)
    assume "\<not> real (hits P 0 d) / real d \<le> M"
    then obtain a where lo: "a > M" and high: "a < real (hits P 0 d) / real d"
      using dense by (meson not_le)
    obtain m where m: "m>0" and small: "\<forall>s. real (hits P s m) \<le> a * real m"
      using low lo unfolding weyl_le_def by blast
    have run: "real (hits P 0 (m*d)) \<le> a * real (m*d)"
      by (rule hits_multi) (use small in blast)
    have eq: "hits P 0 (m*d) = hits P 0 d * m"
      by (subst mult.commute) (rule periodic_multiple[where P=P and d=d, OF period])
    have q: "real (hits P 0 d) * real m \<le> (a * real d) * real m"
      using run unfolding eq by (simp add: mult_ac)
    have "real (hits P 0 d) \<le> a * real d" using q m by (simp add: mult_le_cancel_right)
    then show False using high d by (simp add: less_divide_eq)
  qed
next
  assume q: "real (hits P 0 d) / real d \<le> M"
  show "weyl_le P M"
  proof (unfold weyl_le_def, intro allI impI)
    fix a :: real
    assume a: "M < a"
    have "real (hits P 0 d) / real d \<le> a" by (rule order_trans[OF q less_imp_le[OF a]])
    then have h: "real (hits P 0 d) \<le> a * real d" using d by (simp add: divide_le_eq)
    have each: "real (hits P s d) \<le> a * real d" for s
      by (subst periodic_hits[where P=P and d=d, OF period]) (rule h)
    show "\<exists>m>0. \<forall>s. real (hits P s m) \<le> a * real m"
      by (rule exI[of _ d], rule conjI[OF d], rule allI, rule each)
  qed
qed

lemma charge_period:
  fixes a b :: nat
  assumes b: "0<b" and c: "weyl_le P M" and m: "M < 1"
      and h: "hits P 0 (max b a) = a" and per: "\<And>s. P (s + max b a) = P s"
  shows "real a / real b \<le> M"
proof -
  have d: "0 < max b a" using b by simp
  have r: "real a / real (max b a) \<le> M"
    using c periodic_rate[where P=P and M=M, OF d per] h by simp
  have "a \<le> b"
  proof (rule ccontr)
    assume "\<not> a \<le> b"
    then have eq: "max b a = a" by simp
    have "1 \<le> M" using r d unfolding eq by simp
    with m show False by simp
  qed
  then show ?thesis using r by simp
qed

end
