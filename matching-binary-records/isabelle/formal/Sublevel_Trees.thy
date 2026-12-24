theory Sublevel_Trees
  imports Dyadic_Quotes
begin

section \<open>Simultaneous witnesses to strict rational sublevels\<close>

type_synonym gates = "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vertex \<Rightarrow> vertex \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool"

definition accepts :: "gates \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vertex \<Rightarrow> vertex \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "accepts A n j x y b \<longleftrightarrow>
     (\<forall>k. A n j k (front k x) (front k y) (front k b))"

definition sublevel_trees :: "(vertex \<Rightarrow> vertex \<Rightarrow> real) \<Rightarrow> gates \<Rightarrow> bool" where
  "sublevel_trees d A \<longleftrightarrow> (\<forall>n j x y.
     (d x y < dyad n j + 2*(1/2)^n) = (\<exists>b. accepts A n j x y b))"

definition witness :: "ticket \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "witness z n k = snd (snd (snd (z (prod_encode (n,k)))))"

definition certificates :: "gates \<Rightarrow> ticket set" where
  "certificates A = {z. consistent z \<and>
      (\<forall>n. accepts A n (units n z) (source z) (target z) (witness z n))}"

definition assemble :: "vertex \<Rightarrow> vertex \<Rightarrow> real \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> ticket" where
  "assemble x y q b k =
     (x k, y k, approx_units q (Suc k), b (fst (prod_decode k)) (snd (prod_decode k)))"

lemma assemble_source [simp]: "source (assemble x y q b) = x"
  by (rule ext) (simp add: source_def assemble_def)

lemma assemble_target [simp]: "target (assemble x y q b) = y"
  by (rule ext) (simp add: target_def assemble_def)

lemma assemble_witness [simp]: "witness (assemble x y q b) n = b n"
  by (rule ext) (simp add: witness_def assemble_def)

lemma assemble_units [simp]: "units n (assemble x y q b) = approx_units q n"
  by (cases n) (simp_all add: units_def assemble_def approx_units_def)

lemma tickets_complete:
  assumes normal: "sublevel_trees d A" and lo: "0 \<le> d x y" and hi: "d x y \<le> 1"
  shows "\<exists>z\<in>certificates A. source z=x \<and> target z=y \<and> quotes z (d x y)"
proof -
  let ?q = "d x y"
  let ?m = "approx_units ?q"
  have bound: "d x y < dyad n (?m n) + 2*(1/2)^n" for n
  proof -
    have le: "d x y \<le> dyad n (?m n) + (1/2)^n"
      using dyadic_approximation[OF lo hi, of n] by (simp only: diff_le_eq)
    show ?thesis by (rule order_le_less_trans[OF le]) simp
  qed
  have each: "\<forall>n. \<exists>b. accepts A n (?m n) x y b"
    using normal bound unfolding sublevel_trees_def by metis
  obtain b where ok: "\<forall>n. accepts A n (?m n) x y (b n)"
    using choice[OF each] by blast
  let ?z = "assemble x y ?q b"
  have q: "quotes ?z (d x y)" unfolding quotes_def
    by (simp only: rate_dyad assemble_units, intro allI, rule dyadic_approximation[OF lo hi])
  have z: "?z \<in> certificates A"
    using quotes_consistent[OF q] ok unfolding certificates_def by simp
  show ?thesis by (rule bexI[of _ ?z, OF _ z]) (simp add: q)
qed

lemma tickets_sound:
  assumes normal: "sublevel_trees d A" and z: "z \<in> certificates A"
  shows "\<exists>q. quotes z q \<and> d (source z) (target z) \<le> q"
proof -
  have good: "consistent z" using z unfolding certificates_def by simp
  obtain q where q: "quotes z q" by (rule consistent_quotes[OF good]) assumption
  have bound: "d (source z) (target z) < rate n z + 2*(1/2)^n" for n
  proof -
    have a: "accepts A n (units n z) (source z) (target z) (witness z n)"
      using z unfolding certificates_def by auto
    have "\<exists>b. accepts A n (units n z) (source z) (target z) b" using a by blast
    then show ?thesis using normal unfolding sublevel_trees_def rate_dyad by metis
  qed
  show ?thesis by (rule exI[of _ q]) (rule conjI[OF q threshold[OF q bound]])
qed

end
