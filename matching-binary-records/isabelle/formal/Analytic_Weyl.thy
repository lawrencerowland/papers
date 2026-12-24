theory Analytic_Weyl
  imports Sublevel_Trees
begin

section \<open>The simultaneous certificate set is closed\<close>

lemma units_front [simp]: "units n (front n z) = units n z"
  by (simp add: units_def front_def)

lemma same_units:
  assumes p: "front N z = front N v" and le: "n \<le> N"
  shows "units n z = units n v"
proof -
  have eq: "front n z = front n v"
    using arg_cong[OF p, of "front n"] le by simp
  show ?thesis using arg_cong[OF eq, of "units n"] by simp
qed

lemma same_prefix:
  assumes p: "front N z = front N v" and le: "k \<le> N"
  shows "front k (source z) = front k (source v)"
        "front k (target z) = front k (target v)"
proof -
  have eq: "front k z = front k v" using arg_cong[OF p, of "front k"] le by simp
  show "front k (source z) = front k (source v)"
    using arg_cong[OF eq, of "\<lambda>w. front k (source w)"] by simp
  show "front k (target z) = front k (target v)"
    using arg_cong[OF eq, of "\<lambda>w. front k (target w)"] by simp
qed

lemma same_witness:
  assumes p: "front N z = front N v"
      and large: "\<And>i. i<k \<Longrightarrow> prod_encode (n,i)<N"
  shows "front k (witness z n) = front k (witness v n)"
proof (rule ext)
  fix i
  show "front k (witness z n) i = front k (witness v n) i"
  proof (cases "i<k")
    case False
    then show ?thesis by (simp add: front_def)
  next
    case True
    have "z (prod_encode (n,i)) = v (prod_encode (n,i))"
      using fun_cong[OF p, of "prod_encode (n,i)"] large[OF True] by (simp add: front_def)
    then show ?thesis by (simp add: front_def witness_def)
  qed
qed

lemma finite_request:
  obtains N where "n\<le>N" "k\<le>N" "\<And>i. i<k \<Longrightarrow> prod_encode (n,i)<N"
proof -
  let ?S = "(\<lambda>i. prod_encode (n,i)) ` {..<k}"
  let ?N = "Suc (max (max n k) (Max ?S))"
  have a: "n\<le>?N" "k\<le>?N" by simp_all
  have b: "prod_encode (n,i) < ?N" if "i<k" for i
  proof -
    have m: "prod_encode (n,i) \<in> ?S" using that by auto
    have "prod_encode (n,i) \<le> Max ?S" by (rule Max_ge[OF _ m]) simp
    then show ?thesis by simp
  qed
  show thesis by (rule that[OF a b])
qed

lemma tickets_closed: "closed_by_prefix (certificates A)"
proof (unfold closed_by_prefix_def, intro allI impI)
  fix z
  assume approximates: "\<forall>n. front n z \<in> front n ` certificates A"
  have extend: "\<exists>v\<in>certificates A. front N z = front N v" for N
    using approximates by blast
  have coherent: "consistent z"
  proof (unfold consistent_def, intro allI)
    fix i j
    obtain v where v: "v \<in> certificates A" and p: "front (max i j) z = front (max i j) v"
      using extend[of "max i j"] by blast
    have quote: "rate i v \<le> rate j v + (1/2)^j"
      using v unfolding certificates_def consistent_def by blast
    have ei: "units i z = units i v" and ej: "units j z = units j v"
      by (rule same_units[OF p], simp)+
    show "rate i z \<le> rate j z + (1/2)^j" using quote unfolding rate_dyad ei ej .
  qed
  have passes: "accepts A n (units n z) (source z) (target z) (witness z n)" for n
  proof (unfold accepts_def, intro allI)
    fix k
    obtain N where n: "n \<le> N" and k: "k \<le> N"
      and large: "\<And>i. i<k \<Longrightarrow> prod_encode (n,i)<N"
      by (rule finite_request[where n=n and k=k]) (rule that, assumption+)
    obtain v where v: "v \<in> certificates A" and p: "front N z = front N v"
      using extend[of N] by blast
    have gate: "A n (units n v) k (front k (source v)) (front k (target v)) (front k (witness v n))"
      using v unfolding certificates_def accepts_def by blast
    have ew: "front k (witness z n) = front k (witness v n)"
      by (rule same_witness[OF p]) (rule large, assumption)
    show "A n (units n z) k (front k (source z)) (front k (target z)) (front k (witness z n))"
      unfolding same_units[OF p n] same_prefix[OF p k] ew by (rule gate)
  qed
  show "z \<in> certificates A" unfolding certificates_def using coherent passes by simp
qed

section \<open>From strict sublevel trees to one binary schedule\<close>

theorem closed_presentation:
  assumes d: "unit_pseudometric d" and normal: "sublevel_trees d A"
  shows "presents d (certificates A)"
proof (unfold presents_def, intro conjI allI ballI)
  show "closed_by_prefix (certificates A)" by (rule tickets_closed)
next
  fix z
  assume "z \<in> certificates A"
  then show "\<exists>q. quotes z q \<and> d (source z) (target z) \<le> q" by (rule tickets_sound[OF normal])
next
  fix x y
  show "\<exists>z\<in>certificates A. source z = x \<and> target z = y \<and> quotes z (d x y)"
    by (rule tickets_complete[OF normal]) (use d in \<open>unfold unit_pseudometric_def, blast\<close>)+
qed

theorem analytic_transport_code:
  assumes d: "unit_pseudometric d" and normal: "sublevel_trees d A"
  shows "\<exists>W. installed d (certificates A) W \<and> represents d (certificates A) W"
  by (rule binary_representation[OF d closed_presentation[OF d normal]])

end
