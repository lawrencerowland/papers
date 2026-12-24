theory Parity_Boundary
  imports Complex_Main
begin

section \<open>Parity and distance in a finite graph\<close>

definition crosses :: "'i set \<Rightarrow> ('i \<Rightarrow> 'v) \<Rightarrow> ('i \<Rightarrow> 'v) \<Rightarrow> 'v set \<Rightarrow> 'i set" where
  "crosses I a b U = {i \<in> I. (a i \<in> U) \<noteq> (b i \<in> U)}"

definition ends_at :: "'i set \<Rightarrow> ('i \<Rightarrow> 'v) \<Rightarrow> ('i \<Rightarrow> 'v) \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "ends_at I a b x y \<longleftrightarrow>
     (\<forall>U. odd (card (crosses I a b U)) = ((x \<in> U) \<noteq> (y \<in> U)))"

lemma crosses_empty [simp]: "crosses {} a b U = {}"
  by (simp add: crosses_def)

lemma crosses_insert:
  "crosses (insert i I) a b U =
   (if (a i \<in> U) \<noteq> (b i \<in> U)
    then insert i (crosses I a b U) else crosses I a b U)"
  by (auto simp: crosses_def)

lemma crosses_finite [simp]: "finite I \<Longrightarrow> finite (crosses I a b U)"
  by (simp add: crosses_def)

lemma odd_insert:
  assumes "finite I" "i \<notin> I"
  shows "odd (card (crosses (insert i I) a b U)) =
    (odd (card (crosses I a b U)) \<noteq> ((a i \<in> U) \<noteq> (b i \<in> U)))"
proof -
  have "i \<notin> crosses I a b U" using assms by (simp add: crosses_def)
  with assms show ?thesis by (simp add: crosses_insert)
qed

lemma incident:
  assumes "ends_at I a b x y" "x \<noteq> y"
  obtains i where "i \<in> I" "(a i = x) \<noteq> (b i = x)"
proof -
  have "odd (card (crosses I a b {x}))"
    using assms by (simp add: ends_at_def)
  then have "crosses I a b {x} \<noteq> {}" by auto
  then obtain i where "i \<in> crosses I a b {x}" by blast
  then show ?thesis using that unfolding crosses_def by auto
qed

lemma remove_incident:
  assumes f: "finite I" and fresh: "i \<notin> I"
      and h: "ends_at (insert i I) a b x y"
      and at: "a i = x \<and> b i = z \<or> b i = x \<and> a i = z"
  shows "ends_at I a b z y"
proof (unfold ends_at_def, intro allI)
  fix U
  have "odd (card (crosses (insert i I) a b U)) = ((x \<in> U) \<noteq> (y \<in> U))"
    using h unfolding ends_at_def by blast
  then show "odd (card (crosses I a b U)) = ((z \<in> U) \<noteq> (y \<in> U))"
    unfolding odd_insert[OF f fresh] using at by blast
qed

lemma edge_sum_bound:
  fixes d :: "'v \<Rightarrow> 'v \<Rightarrow> real"
  assumes nonneg: "\<And>u v. 0 \<le> d u v"
      and refl: "\<And>u. d u u = 0"
      and sym: "\<And>u v. d u v = d v u"
      and tri: "\<And>u v w. d u w \<le> d u v + d v w"
      and fin: "finite I" and ep: "ends_at I a b x y"
  shows "d x y \<le> (\<Sum>i\<in>I. d (a i) (b i))"
  using fin ep
proof (induction I arbitrary: x rule: finite_psubset_induct)
  case (psubset I)
  show ?case
  proof (cases "x = y")
    case True
    have "0 \<le> (\<Sum>i\<in>I. d (a i) (b i))" by (rule sum_nonneg) (rule nonneg)
    with True show ?thesis by (simp add: refl)
  next
    case False
    obtain i where i: "i \<in> I" "(a i = x) \<noteq> (b i = x)"
      using incident[OF psubset.prems False] by blast
    let ?J = "I - {i}"
    let ?z = "if a i = x then b i else a i"
    have jf: "finite ?J" using psubset.hyps by simp
    have ji: "insert i ?J = I" using i by auto
    have sub: "?J \<subset> I" using i by auto
    have orient: "a i = x \<and> b i = ?z \<or> b i = x \<and> a i = ?z"
      using i by auto
    have h: "ends_at (insert i ?J) a b x y" using psubset.prems ji by simp
    have new: "ends_at ?J a b ?z y"
      by (rule remove_incident[OF jf _ h orient]) simp
    have tail: "d ?z y \<le> (\<Sum>j\<in>?J. d (a j) (b j))"
      using psubset.IH[OF sub new] .
    have de: "d x ?z = d (a i) (b i)" using i sym[of x "a i"] by auto
    have split: "(\<Sum>j\<in>I. d (a j) (b j)) =
                  d (a i) (b i) + (\<Sum>j\<in>?J. d (a j) (b j))"
      using sum.insert[OF jf, of i "\<lambda>j. d (a j) (b j)"] by (simp add: i insert_absorb)
    show ?thesis using tri[where u=x and v="?z" and w=y] tail de split by linarith
  qed
qed

section \<open>Relabelling and separating endpoints\<close>

lemma ends_reindex:
  assumes bij: "bij_betw h I J"
      and a: "\<And>i. i \<in> I \<Longrightarrow> a i = A (h i)"
      and b: "\<And>i. i \<in> I \<Longrightarrow> b i = B (h i)"
      and ep: "ends_at J A B x y"
  shows "ends_at I a b x y"
proof (unfold ends_at_def, intro allI)
  fix U
  have inj: "inj_on h I" and image: "h ` I = J"
    using bij by (auto simp add: bij_betw_def)
  have eq: "h ` crosses I a b U = crosses J A B U"
    unfolding crosses_def image[symmetric] by (auto simp: a b)
  have inj': "inj_on h (crosses I a b U)"
    by (rule inj_on_subset[OF inj]) (auto simp: crosses_def)
  have "card (crosses I a b U) = card (crosses J A B U)"
    using card_image[OF inj'] eq by simp
  then show "odd (card (crosses I a b U)) = ((x \<in> U) \<noteq> (y \<in> U))"
    using ep unfolding ends_at_def by auto
qed

lemma member_image_restricted:
  assumes "inj_on p V" "v \<in> V"
  shows "(p v \<in> p ` (U \<inter> V)) = (v \<in> U)"
  using assms unfolding inj_on_def by blast

lemma ends_unlabel:
  assumes inj: "inj_on p (insert x (insert y (a ` I \<union> b ` I)))"
      and ep: "ends_at I (p \<circ> a) (p \<circ> b) (p x) (p y)"
  shows "ends_at I a b x y"
proof (unfold ends_at_def, intro allI)
  fix U
  let ?V = "insert x (insert y (a ` I \<union> b ` I))"
  let ?W = "p ` (U \<inter> ?V)"
  have inverse: "(p v \<in> ?W) = (v \<in> U)" if "v \<in> ?V" for v
    by (rule member_image_restricted[OF inj that])
  have eq: "crosses I (p \<circ> a) (p \<circ> b) ?W = crosses I a b U"
    proof (rule set_eqI)
    fix i
    show "(i \<in> crosses I (p \<circ> a) (p \<circ> b) ?W) = (i \<in> crosses I a b U)"
    proof (cases "i \<in> I")
      case True
      have mema: "a i \<in> ?V" and memb: "b i \<in> ?V" using True by auto
      show ?thesis by (simp add: crosses_def inverse[OF mema] inverse[OF memb])
    qed (simp add: crosses_def)
  qed
  have "odd (card (crosses I (p \<circ> a) (p \<circ> b) ?W)) = ((p x \<in> ?W) \<noteq> (p y \<in> ?W))"
    using ep unfolding ends_at_def by (rule spec)
  then show "odd (card (crosses I a b U)) = ((x \<in> U) \<noteq> (y \<in> U))"
    by (simp add: eq inverse)
qed

lemma finite_separation:
  fixes pr :: "nat \<Rightarrow> 'v \<Rightarrow> 'u"
  assumes sep: "\<And>x y. x \<noteq> y \<Longrightarrow> eventually (\<lambda>n. pr n x \<noteq> pr n y) sequentially"
      and fin: "finite V"
  shows "\<exists>k. inj_on (pr (N+k)) V"
proof -
  have sep': "eventually (\<lambda>n. pr n x = pr n y \<longrightarrow> x = y) sequentially" for x y
    by (cases "x = y") (simp_all add: sep)
  have "eventually (\<lambda>n. \<forall>x\<in>V. \<forall>y\<in>V. pr n x = pr n y \<longrightarrow> x = y) sequentially"
    by (simp only: eventually_ball_finite_distrib[OF fin] sep') simp
  then obtain m where m: "\<And>n. m \<le> n \<Longrightarrow> inj_on (pr n) V"
    unfolding eventually_sequentially inj_on_def by blast
  show ?thesis by (rule exI[of _ m], rule m) simp
qed
end

