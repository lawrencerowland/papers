theory Countable_Diagrams
  imports Complex_Main "HOL-Library.Countable_Set"
begin

section \<open>Extending countable partial maps in the ground universe\<close>

definition near :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "near i j \<longleftrightarrow> i = Suc j \<or> j = Suc i"

definition exhibits ::
  "('a \<Rightarrow> nat) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('v \<Rightarrow> nat) \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow>
   'a set \<Rightarrow> ('a \<Rightarrow> 'v) \<Rightarrow> bool" where
  "exhibits d e l r X f \<longleftrightarrow> inj_on f X \<and> (\<forall>x\<in>X. l (f x) = d x) \<and>
    (\<forall>x\<in>X. \<forall>y\<in>X. r (f x) (f y) = e x y)"

locale column =
  fixes l :: "'v \<Rightarrow> nat" and r :: "'v \<Rightarrow> 'v \<Rightarrow> bool" and h :: nat
  assumes levels: "\<And>v. l v \<le> h"
      and symm: "\<And>x y. r x y = r y x"
      and local_edge: "\<And>x y. r x y \<Longrightarrow> near (l x) (l y)"
      and fresh: "\<And>j A C P. 0 < j \<Longrightarrow> j \<le> h \<Longrightarrow> countable A \<Longrightarrow> countable C \<Longrightarrow>
                  (\<And>x. x \<in> A \<Longrightarrow> P x \<Longrightarrow> near j (l x)) \<Longrightarrow>
                  \<exists>y. y \<notin> C \<and> l y = j \<and> (\<forall>x\<in>A. r y x = P x)"
begin

lemma no_loop [simp]: "\<not> r x x"
  using local_edge[of x x] by (auto simp: near_def)

lemma add_vertex:
  fixes d :: "'a \<Rightarrow> nat" and e :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes ct: "countable S" "countable C"
    and old: "exhibits d e l r S f" and outside: "x \<notin> S"
    and height: "0 < d x" "d x \<le> h"
    and sy: "\<And>y. y \<in> insert x S \<Longrightarrow> e x y = e y x"
    and adj: "\<And>y. y \<in> insert x S \<Longrightarrow> e x y \<Longrightarrow> near (d x) (d y)"
  shows "\<exists>g. exhibits d e l r (insert x S) g \<and> (\<forall>y\<in>S. g y = f y) \<and> g x \<notin> C"
proof -
  from old have inj: "inj_on f S" and lev: "\<And>y. y \<in> S \<Longrightarrow> l (f y) = d y"
    by (auto simp: exhibits_def)
  let ?P = "\<lambda>u. e x (inv_into S f u)"
  have good: "\<And>u. u \<in> f ` S \<Longrightarrow> ?P u \<Longrightarrow> near (d x) (l u)"
    by (auto simp: inv_into_f_f[OF inj] lev intro: adj)
  have ca: "countable (f ` S)" and cc: "countable (C \<union> f ` S)"
    using ct by auto
  obtain z where z: "z \<notin> C \<union> f ` S" "l z = d x" "\<forall>u\<in>f ` S. r z u = ?P u"
    using fresh[where P="?P", OF height ca cc] good by (metis)
  have left: "\<And>y. y \<in> S \<Longrightarrow> r z (f y) = e x y"
    using z(3) by (simp add: inv_into_f_f[OF inj])
  have right: "\<And>y. y \<in> S \<Longrightarrow> r (f y) z = e y x"
    by (metis left symm sy insert_iff)
  have loop: "\<not> e x x" using adj[of x] by (auto simp: near_def)
  let ?g = "f(x := z)"
  have "inj_on ?g (insert x S)"
    using inj outside z(1) by (auto simp: inj_on_def)
  then have "exhibits d e l r (insert x S) ?g"
    using outside z(2) old left right loop by (auto simp: exhibits_def)
  then show ?thesis using outside z(1) by (intro exI[of _ ?g]) auto
qed

theorem countable_diagram:
  fixes d :: "'a \<Rightarrow> nat" and e :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes ct: "countable X" "countable C" and sub: "Z \<subseteq> X"
    and old: "exhibits d e l r Z t"
    and height: "\<And>x. x \<in> X - Z \<Longrightarrow> 0 < d x \<and> d x \<le> h"
    and sy: "\<And>x y. x \<in> X \<Longrightarrow> y \<in> X \<Longrightarrow> e x y = e y x"
    and adj: "\<And>x y. x \<in> X \<Longrightarrow> y \<in> X \<Longrightarrow> e x y \<Longrightarrow> near (d x) (d y)"
  shows "\<exists>f. exhibits d e l r X f \<and> (\<forall>z\<in>Z. f z = t z) \<and> (\<forall>x\<in>X-Z. f x \<notin> C)"
proof -
  obtain a :: "'a \<Rightarrow> nat" where index: "inj_on a X" using ct(1) by (rule countableE)
  let ?S = "\<lambda>n. Z \<union> {x \<in> X. a x < n}"
  let ?I = "\<lambda>n f. exhibits d e l r (?S n) f \<and> (\<forall>z\<in>Z. f z = t z) \<and> (\<forall>x\<in>?S n - Z. f x \<notin> C)"
  let ?Q = "\<lambda>n f g. \<forall>y\<in>?S n. g y = f y"
  have incl: "\<And>n. ?S n \<subseteq> X" using sub by blast
  have mono: "\<And>n m. n \<le> m \<Longrightarrow> ?S n \<subseteq> ?S m" by auto
  have init: "\<exists>f. ?I 0 f" using old by (intro exI[of _ t]) auto
  have step: "\<And>f n. ?I n f \<Longrightarrow> \<exists>g. ?I (Suc n) g \<and> ?Q n f g"
  proof -
    fix f n
    assume ih: "?I n f"
    show "\<exists>g. ?I (Suc n) g \<and> ?Q n f g"
    proof (cases "?S (Suc n) \<subseteq> ?S n")
      case True
      then have "?S (Suc n) = ?S n" using mono[of n "Suc n"] by auto
      with ih show ?thesis by (intro exI[of _ f]) auto
    next
      case False
      then obtain x where x: "x \<in> ?S (Suc n)" "x \<notin> ?S n" by blast
      have ax: "a x = n" and xx: "x \<in> X - Z" using x by auto
      have eq: "?S (Suc n) = insert x (?S n)"
      proof -
        have "\<And>y. y \<in> X \<Longrightarrow> a y = n \<Longrightarrow> y = x"
          using xx index ax by (auto simp: inj_on_def)
        then show ?thesis using xx ax by (auto simp: less_Suc_eq)
      qed
      have subset: "insert x (?S n) \<subseteq> X" using incl[of "Suc n"] eq by simp
      have cs: "countable (?S n)" by (rule countable_subset[OF incl ct(1)])
      have ex: "exhibits d e l r (?S n) f" using ih by blast
      have syx: "\<And>y. y \<in> insert x (?S n) \<Longrightarrow> e x y = e y x" using subset sy by blast
      have adx: "\<And>y. y \<in> insert x (?S n) \<Longrightarrow> e x y \<Longrightarrow> near (d x) (d y)" using subset adj by blast
      obtain g where g: "exhibits d e l r (insert x (?S n)) g" "\<forall>y\<in>?S n. g y = f y" "g x \<notin> C"
        using add_vertex[OF cs ct(2) ex x(2) height[OF xx, THEN conjunct1]
           height[OF xx, THEN conjunct2] syx adx] by blast
      show ?thesis unfolding eq using ih g by (intro exI[of _ g]) auto
    qed
  qed
  have "\<exists>F. \<forall>n. ?I n (F n) \<and> ?Q n (F n) (F (Suc n))"
    by (rule dependent_nat_choice[where P="?I" and Q="?Q", OF init]) (rule step, assumption)
  then obtain F where cq: "\<forall>n. ?I n (F n) \<and> ?Q n (F n) (F (Suc n))" by (rule exE)
  have p: "\<And>n. ?I n (F n)" and q: "\<And>n. ?Q n (F n) (F (Suc n))"
    by (rule conjunct1[OF spec[OF cq]], rule conjunct2[OF spec[OF cq]])
  have stable: "\<And>n m x. n \<le> m \<Longrightarrow> x \<in> ?S n \<Longrightarrow> F m x = F n x"
  proof -
    fix n m x
    assume le: "n \<le> m" and member: "x \<in> ?S n"
    show "F m x = F n x" using le
    proof (induction m rule: nat_induct_at_least)
      case base show ?case by simp
    next
      case (Suc i)
      then have "x \<in> ?S i" using member mono[of n i] by blast
      with q[of i] Suc show ?case by auto
    qed
  qed
  let ?f = "\<lambda>x. F (Suc (a x)) x"
  have agree: "\<And>x n. x \<in> X \<Longrightarrow> a x < n \<Longrightarrow> ?f x = F n x"
    by (rule sym, rule stable) auto
  have pair: "\<And>x y. x \<in> X \<Longrightarrow> y \<in> X \<Longrightarrow>
    (?f x = ?f y \<longrightarrow> x = y) \<and> r (?f x) (?f y) = e x y"
  proof -
    fix x y assume xy: "x \<in> X" "y \<in> X"
    let ?n = "Suc (max (a x) (a y))"
    have ax: "?f x = F ?n x" and ay: "?f y = F ?n y" using xy by (auto intro: agree)
    have "x \<in> ?S ?n" "y \<in> ?S ?n" using xy by auto
    then show "(?f x = ?f y \<longrightarrow> x = y) \<and> r (?f x) (?f y) = e x y"
      unfolding ax ay using p[of ?n] by (auto simp: exhibits_def inj_on_def)
  qed
  have lev: "\<And>x. x \<in> X \<Longrightarrow> l (?f x) = d x"
  proof -
    fix x assume "x \<in> X"
    with p[of "Suc (a x)"] show "l (?f x) = d x" unfolding exhibits_def by auto
  qed
  have ext: "exhibits d e l r X ?f" using lev pair by (auto simp: exhibits_def inj_on_def)
  have agrees: "\<forall>z\<in>Z. ?f z = t z" using p by blast
  have avoid: "\<forall>x\<in>X-Z. ?f x \<notin> C"
  proof
    fix x assume "x \<in> X - Z"
    with p[of "Suc (a x)"] show "?f x \<notin> C" by auto
  qed
  show ?thesis using ext agrees avoid by blast
qed

end
end
