theory Closed_Branches
  imports Ledger_Bound
begin

section \<open>Prefix trees of closed sets of streams\<close>

definition front :: "nat \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'a)" where
  "front n z i = (if i<n then z i else undefined)"

definition closed_by_prefix :: "(nat \<Rightarrow> 'a) set \<Rightarrow> bool" where
  "closed_by_prefix F \<longleftrightarrow> (\<forall>z. (\<forall>n. front n z \<in> front n ` F) \<longrightarrow> z \<in> F)"

lemma front_twice [simp]: "n \<le> m \<Longrightarrow> front n (front m z) = front n z"
  by (rule ext) (auto simp: front_def)

lemma prefix_separates:
  assumes "x \<noteq> y"
  shows "eventually (\<lambda>n. front n x \<noteq> front n y) sequentially"
proof -
  obtain i where diff: "x i \<noteq> y i" using assms unfolding fun_eq_iff by auto
  have h: "front n x \<noteq> front n y" if "i<n" for n
    using diff that by (auto simp: fun_eq_iff front_def)
  show ?thesis using eventually_gt_at_top[of i] by eventually_elim (rule h)
qed

lemma coherent_letters:
  assumes step: "\<And>k. front (N+k) (b (Suc k)) = b k"
      and i: "i < N+k"
  shows "b (k+j) i = b k i"
proof (induction j)
  case 0
  show ?case by simp
next
  case (Suc j)
  have "front (N+(k+j)) (b (Suc (k+j))) i = b (k+j) i"
    by (simp only: step)
  then show ?case using Suc i by (simp add: front_def)
qed

lemma branch_of_closed:
  fixes F :: "(nat \<Rightarrow> 'a) set"
  assumes cl: "closed_by_prefix F"
      and path: "follows (\<lambda>n. front n ` F) front N b"
  obtains z where "z \<in> F" "\<And>k. b k = front (N+k) z"
proof -
  let ?z = "\<lambda>i. b (Suc i) i"
  have mem: "b k \<in> front (N+k) ` F" for k using path unfolding follows_def by auto
  have step: "front (N+k) (b (Suc k)) = b k" for k using path unfolding follows_def by auto
  have aligned: "b k = front (N+k) ?z" for k
  proof (rule ext)
    fix i
    show "b k i = front (N+k) ?z i"
    proof (cases "i < N+k")
      case True
      have eq: "b (k+Suc i) i = b k i"
        by (rule coherent_letters[where b=b and N=N]) (rule step, rule True)
      have alt: "b (Suc i+k) i = b (Suc i) i"
        by (rule coherent_letters[where b=b and N=N]) (rule step, simp)
      have "b (Suc i+k) i = b (k+Suc i) i" by (simp only: add.commute)
      then show ?thesis using eq alt True by (simp add: front_def)
    next
      case False
      obtain w where "b k = front (N+k) w" using mem[of k] by auto
      then show ?thesis using False by (simp add: front_def)
    qed
  qed
  have approx: "front n ?z \<in> front n ` F" for n
  proof -
    obtain w where w: "w \<in> F" "b n = front (N+n) w" using mem[of n] by auto
    have "front n (front (N+n) ?z) = front n (front (N+n) w)"
      using aligned[of n] w(2) by simp
    then have "front n ?z = front n w" by simp
    then show ?thesis using w(1) by auto
  qed
  have "?z \<in> F" using cl approx unfolding closed_by_prefix_def by blast
  then show thesis by (rule that) (rule aligned)
qed

section \<open>A closed presentation by priced edges\<close>

type_synonym vertex = "nat \<Rightarrow> bool"
type_synonym ticket = "nat \<Rightarrow> bool \<times> bool \<times> nat \<times> nat"

definition source :: "ticket \<Rightarrow> vertex" where
  "source z i = fst (z i)"

definition target :: "ticket \<Rightarrow> vertex" where
  "target z i = fst (snd (z i))"

definition units :: "nat \<Rightarrow> ticket \<Rightarrow> nat" where
  "units n z = (if n=0 then 0 else fst (snd (snd (z (n-1)))))"

definition rate :: "nat \<Rightarrow> ticket \<Rightarrow> real" where
  "rate n z = real (units n z) / real (2^n :: nat)"

lemma read_front [simp]:
  "front n (source (front n z)) = front n (source z)"
  "front n (target (front n z)) = front n (target z)"
  "rate n (front n z) = rate n z"
  by (auto simp: source_def target_def front_def rate_def units_def fun_eq_iff)

locale closed_prices =
  fixes d :: "vertex \<Rightarrow> vertex \<Rightarrow> real" and F :: "ticket set"
  assumes nonnegative: "\<And>x y. 0 \<le> d x y"
      and zero: "\<And>x. d x x = 0"
      and symmetric: "\<And>x y. d x y = d y x"
      and triangle_rule: "\<And>x y z. d x z \<le> d x y + d y z"
      and closed: "closed_by_prefix F"
      and true_cost: "\<And>z. z \<in> F \<Longrightarrow>
         \<exists>q. ((\<lambda>n. rate n z) \<longlongrightarrow> q) sequentially \<and> d (source z) (target z) \<le> q"
begin

sublocale prefix: priced_tree d front "\<lambda>n. front n ` F" front
           "\<lambda>n t. front n (source t)" "\<lambda>n t. front n (target t)" rate
proof
  show "\<And>u v. 0 \<le> d u v" by (rule nonnegative)
  show "\<And>u. d u u = 0" by (rule zero)
  show "\<And>u v. d u v = d v u" by (rule symmetric)
  show "\<And>u v z. d u z \<le> d u v + d v z" by (rule triangle_rule)
  show "\<And>x y. x \<noteq> y \<Longrightarrow> eventually (\<lambda>n. front n x \<noteq> front n y) sequentially"
    by (rule prefix_separates)
  fix N b
  assume path: "follows (\<lambda>n. front n ` F) front N b"
  obtain z where z: "z \<in> F" and step: "\<And>k. b k = front (N+k) z"
    by (rule branch_of_closed[OF closed path]) (rule that, assumption+)
  obtain q where conv: "((\<lambda>n. rate n z) \<longlongrightarrow> q) sequentially"
       and bound: "d (source z) (target z) \<le> q"
    using true_cost[OF z] by blast
  have tail: "((\<lambda>k. rate (N+k) z) \<longlongrightarrow> q) sequentially"
    using LIMSEQ_ignore_initial_segment[OF conv, of N] by (simp add: add.commute)
  show "\<exists>a c q. (\<forall>k. front (N+k) (source (b k)) = front (N+k) a \<and>
            front (N+k) (target (b k)) = front (N+k) c) \<and>
            ((\<lambda>k. rate (N+k) (b k)) \<longlongrightarrow> q) sequentially \<and> d a c \<le> q"
    by (intro exI[of _ "source z"] exI[of _ "target z"] exI[of _ q])
       (simp add: step tail bound)
qed

end

end

