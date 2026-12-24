theory Equivariant_Readings
  imports Category_Bounds "HOL-Library.Countable"
begin

section \<open>From Borel readings to equivariant continuous readings\<close>

text \<open>The locale records the Baire facts used in the argument. A small set
  is meagre. Each displayed comparison set has the Baire property, so if
  nonmeagre it is comeagre in a ball.\<close>

locale reading_action = category_bounds tiny
  for tiny :: "'g set \<Rightarrow> bool" +
  fixes move :: "'g \<Rightarrow> 'x \<Rightarrow> 'x" and mul :: "'g \<Rightarrow> 'g \<Rightarrow> 'g"
    and r :: "'g \<Rightarrow> 'g \<Rightarrow> real" and s :: "nat \<Rightarrow> 'x \<Rightarrow> real" and M :: "nat \<Rightarrow> real"
  assumes mul_move: "\<And>g h x. move h (move g x) = move (mul h g) x"
    and right: "\<And>g a h. r (mul a g) (mul h g) = r a h"
    and right_tiny: "\<And>g A. tiny ((\<lambda>h. mul h g) -` A) = tiny A"
    and r0: "\<And>a h. 0 \<le> r a h"
    and r1: "\<And>a h. r a h \<le> 1"
    and sym: "\<And>a h. r a h = r h a"
    and tri: "\<And>a b h. r b h \<le> r a h + r a b"
    and bounds: "\<And>n x. abs (s n x) \<le> M n"
    and ball: "\<And>a b. 0 < b \<Longrightarrow> \<not>tiny {h. r a h < b}"
    and comparison_open: "\<And>n x y p q. \<not>tiny {h. p < s n (move h x) \<and> s n (move h y) < q}
       \<Longrightarrow> \<exists>a b. 0<b \<and> tiny {h. r a h < b \<and> \<not> (p < s n (move h x) \<and> s n (move h y) < q)}"
    and invariant: "\<And>x y g t.
       (\<forall>n. abs (s n (move g x) - s n (move g y)) \<le> t) =
       (\<forall>n. abs (s n x - s n y) \<le> t)"
begin

definition penalise :: "nat \<Rightarrow> nat \<Rightarrow> 'x \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> real" where
  "penalise n k x a h = s n (move h x) - real k * r a h"

definition form :: "nat \<Rightarrow> nat \<Rightarrow> 'x \<Rightarrow> 'g \<Rightarrow> real" where
  "form n k x a = peak (penalise n k x a)"

lemma top: "penalise n k x a h \<le> M n"
proof -
  have "0 \<le> real k*r a h" by (rule mult_nonneg_nonneg[OF _ r0]) simp
  with bounds[of n "move h x"] show ?thesis unfolding penalise_def by linarith
qed

lemma bottom: "-M n - real k \<le> penalise n k x a h"
proof -
  have "real k*r a h \<le> real k*1" by (rule mult_left_mono[OF r1]) simp
  with bounds[of n "move h x"] show ?thesis unfolding penalise_def by linarith
qed

lemma compare:
  assumes e: "\<And>h. penalise n k x a h \<le> penalise n k y b h + d"
  shows "form n k x a \<le> form n k y b + d"
  unfolding form_def by (rule peak_compare[OF bottom bottom top e])

lemma equivariant:
  "form n k (move g x) a = form n k x (mul a g)"
proof -
  have eq: "penalise n k (move g x) a = (\<lambda>h. penalise n k x (mul a g) (mul h g))"
    by (rule ext, simp only: penalise_def right mul_move)
  show ?thesis unfolding form_def eq by (rule peak_translate[OF right_tiny])
qed

lemma form_lipschitz:
  "abs (form n k x a - form n k x b) \<le> real k * r a b"
proof -
  have step: "form n k x a \<le> form n k x b + real k * r a b" for a b
  proof (rule compare)
    fix h
    have "real k * r b h \<le> real k * (r a h + r a b)"
      by (rule mult_left_mono[OF tri]) simp
    then show "penalise n k x a h \<le> penalise n k x b h + real k * r a b"
      unfolding penalise_def distrib_left by linarith
  qed
  show ?thesis using step[of a b] step[of b a, unfolded sym[of b a]] by linarith
qed

lemma direct:
  assumes c: "\<forall>i. abs (s i x - s i y) \<le> t"
  shows "abs (form n k x a - form n k y a) \<le> t"
proof -
  have d: "abs (s n (move h x) - s n (move h y)) \<le> t" for h
    using c invariant[where x=x and y=y and g=h and t=t] by blast
  have a1: "penalise n k x a h \<le> penalise n k y a h + t" for h
    using d[of h] unfolding penalise_def by linarith
  have a2: "penalise n k y a h \<le> penalise n k x a h + t" for h
    using d[of h] unfolding penalise_def by linarith
  show ?thesis using compare[OF a1] compare[OF a2] by linarith
qed

lemma recover_high:
  assumes b: "0 < b" and sm: "tiny {h. r a h < b \<and> \<not>(p < s n (move h x) \<and> s n (move h y) < q)}"
    and k: "0 < k"
  shows "p \<le> form n k x a"
proof (unfold form_def, rule peak_ge[OF top])
  fix z assume z: "z < p"
  let ?c = "min b ((p - z)/real k)"
  have k0: "0 < real k" by (simp add: k)
  have pos: "0 < ?c" using b z k0 by simp
  show "\<not>tiny {h. z < penalise n k x a h}"
  proof (rule thick_diff[OF ball[OF pos, where a=a] sm], rule subsetI)
    fix h assume h: "h \<in> {h. r a h < ?c}"
    then have "r a h < (p-z)/real k" by simp
    then have less: "real k * r a h < p - z" using k0 by (simp add: less_divide_eq mult.commute)
    have pz: "p < s n (move h x) \<Longrightarrow> z < penalise n k x a h"
      unfolding penalise_def using less by linarith
    show "h \<in> {h. r a h < b \<and> \<not>(p < s n (move h x) \<and> s n (move h y) < q)}
           \<union> {h. z < penalise n k x a h}" using h pz by auto
  qed
qed

lemma recover_low:
  assumes sm: "tiny {h. r a h < b \<and> \<not>(p < s n (move h x) \<and> s n (move h y) < q)}"
    and k: "M n - real k*b \<le> q"
  shows "form n k y a \<le> q"
proof (unfold form_def, rule peak_le[OF bottom], unfold upper_def, rule CollectI, rule down[OF _ sm], rule subsetI)
  fix h assume h: "h \<in> {h. q < penalise n k y a h}"
  have small: "r a h < b"
  proof (rule ccontr)
    assume "\<not> r a h < b"
    then have "real k*b \<le> real k*r a h" by (intro mult_left_mono) auto
    with h k bounds[of n "move h y"] show False unfolding mem_Collect_eq penalise_def by linarith
  qed
  have "0 \<le> real k*r a h" by (rule mult_nonneg_nonneg[OF _ r0]) simp
  with h have "q < s n (move h y)" unfolding mem_Collect_eq penalise_def by linarith
  with small show "h \<in> {h. r a h < b \<and> \<not>(p < s n (move h x) \<and> s n (move h y) < q)}"
    by auto
qed

lemma small_gap:
  assumes no: "\<And>n k a. 0<k \<Longrightarrow> abs (form n k x a - form n k y a) \<le> t"
    and gap: "t < p - q"
  shows "tiny {h. p < s n (move h x) \<and> s n (move h y) < q}"
proof (rule ccontr)
  assume "\<not>tiny {h. p < s n (move h x) \<and> s n (move h y) < q}"
  then obtain a b where b: "0<b" and sm:
    "tiny {h. r a h < b \<and> \<not>(p < s n (move h x) \<and> s n (move h y) < q)}"
    using comparison_open[where n=n and x=x and y=y and p=p and q=q] by blast
  obtain k::nat where k: "max 0 ((M n-q)/b) < real k" using reals_Archimedean2 by blast
  have "M n - q < real k * b" using k by (simp add: b divide_less_eq)
  then have large: "M n - real k * b \<le> q" by linarith
  have pos: "0 < k" using k by auto
  show False using no[OF pos, of n a] recover_high[OF b sm pos] recover_low[OF sm large] gap by linarith
qed

lemma small_order:
  assumes no: "\<And>n k a. 0<k \<Longrightarrow> abs (form n k x a - form n k y a) \<le> t"
    and gap: "t < t'"
  shows "tiny {h. \<exists>n. t' < s n (move h x) - s n (move h y)}"
proof -
  let ?F = "\<lambda>n u. {h. of_rat (u::rat) + t' < s n (move h x) \<and> s n (move h y) < of_rat u}"
  have g: "t < z + t' - z" for z using gap by linarith
  have small: "tiny (?F n (from_nat m))" for n m by (rule small_gap[OF no g])
  have all: "tiny (\<Union>n. \<Union>m. ?F n (from_nat m))" by (rule sequence, rule sequence, rule small)
  show ?thesis
  proof (rule down[OF _ all], rule subsetI)
    fix h assume "h \<in> {h. \<exists>n. t' < s n (move h x) - s n (move h y)}"
    then obtain n where lt: "s n (move h y) < s n (move h x) - t'" by (auto simp: less_diff_eq add.commute)
    obtain u::rat where v: "s n (move h y) < of_rat u" "of_rat u < s n (move h x) - t'"
      using Rats_dense_in_real[OF lt] unfolding Rats_def by blast
    have "h \<in> ?F n (from_nat (to_nat u))" using v by (simp add: less_diff_eq)
    then show "h \<in> (\<Union>n. \<Union>m. ?F n (from_nat m))" by blast
  qed
qed
lemma reverse:
  assumes c: "\<And>n k a. 0<k \<Longrightarrow> abs (form n k x a - form n k y a) \<le> t"
  shows "\<forall>i. abs (s i x - s i y) \<le> t"
proof (rule ccontr)
  assume "\<not> (\<forall>i. abs (s i x - s i y) \<le> t)"
  then obtain i where lt: "t < abs (s i x - s i y)" by (auto simp: not_le)
  obtain u where g: "t < u" and h: "u < abs (s i x - s i y)" using dense[OF lt] by blast
  have n: "\<not> (\<forall>j. abs (s j (move a x) - s j (move a y)) \<le> u)" for a
    using invariant[where x=x and y=y and g=a and t=u] h by (meson not_le)
  have rev: "0<k \<Longrightarrow> abs (form j k y a - form j k x a) \<le> t" for j k a
    by (subst abs_minus_commute) (rule c)
  let ?U = "\<lambda>x y. {a. \<exists>j. u < s j (move a x) - s j (move a y)}"
  have full: "UNIV \<subseteq> ?U x y \<union> ?U y x"
  proof (rule subsetI)
    fix a :: 'g assume "a \<in> UNIV"
    obtain j where "u < abs (s j (move a x) - s j (move a y))"
      using n[of a] by (auto simp: not_le)
    then have "u < s j (move a x) - s j (move a y) \<or> u < s j (move a y) - s j (move a x)" by linarith
    then show "a \<in> ?U x y \<union> ?U y x" by blast
  qed
  have "tiny UNIV" by (rule down[OF full join[OF small_order[OF c g] small_order[OF rev g]]])
  with whole show False by contradiction
qed

theorem exact_readings:
  "(\<forall>n k a. 0<k \<longrightarrow> abs (form n k x a - form n k y a) \<le> t) =
   (\<forall>i. abs (s i x - s i y) \<le> t)"
  using reverse[where x=x and y=y and t=t] direct[where x=x and y=y and t=t] by blast

theorem orbit_readings:
  "(\<exists>g. \<forall>n k a. 0<k \<longrightarrow> abs (form n k x (mul a g) - form n k y a) \<le> t) =
   (\<exists>g. \<forall>i. abs (s i (move g x) - s i y) \<le> t)"
  by (simp only: equivariant[symmetric] exact_readings)
end
end

