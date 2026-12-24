theory Recovery_At_Limits
  imports Moved_Sequence
begin

section \<open>Every uniform reduction carries the hidden relation at the limit\<close>

locale layer_reduction = movable h s
  for h s :: "'a \<Rightarrow> 'a \<Rightarrow> real" +
  fixes f :: "mark \<Rightarrow> 'a"
  assumes forward: "\<And>t. 0<t \<Longrightarrow> \<exists>r>0. \<forall>u v. levels u v < r \<longrightarrow> s (f u) (f v) < t"
    and reverse_small: "\<And>t. 0<t \<Longrightarrow> \<exists>r>0. \<forall>u v. s (f u) (f v) < r \<longrightarrow> levels u v < t"
begin

lemma same_high:
  assumes t: "0<t"
  shows "\<exists>N. \<forall>i\<ge>N. \<forall>j\<ge>N. \<forall>x y. tail_equal x y \<longrightarrow> s (f (x,i)) (f (y,j)) < t"
proof -
  obtain r where r: "0<r" and ok: "\<forall>u v. levels u v<r \<longrightarrow> s (f u) (f v)<t" using forward[OF t] by blast
  obtain N where h: "\<And>k. k\<ge>N \<Longrightarrow> height_of k < r" using heights_arbitrary[OF r] by blast
  show ?thesis by (rule exI[of _ N], intro allI impI) (meson close_levels h ok)
qed

definition reaches :: "rows \<Rightarrow> 'a \<Rightarrow> bool" where
  "reaches x z \<longleftrightarrow> tends_h s (\<lambda>n. f (x,n)) z"

theorem every_row_limit: "\<exists>z. reaches x z"
proof -
  obtain N where speed: "\<And>n i j. N n \<le> i \<Longrightarrow> N n \<le> j \<Longrightarrow> s (f (x,i)) (f (x,j)) < step_limit n"
  proof -
    have r: "tail_equal x x" by (simp add: tail_equal_def)
    have "\<forall>n. \<exists>k. \<forall>i\<ge>k. \<forall>j\<ge>k. s (f (x,i)) (f (x,j)) < step_limit n"
      using same_high[OF step_pos] r by blast
    then show thesis using choice that by metis
  qed
  let ?m = "\<lambda>n. n + max (N n) (N (n-1))"
  have m: "n\<le>?m n" for n by simp
  have quick: "s (f (x,?m n)) (f (x,?m (Suc n))) < step_limit n" for n
    by (rule speed) auto
  obtain z where lim: "tends_h s (\<lambda>n. f (x,?m n)) z" using moved_limit[OF quick] by blast
  show ?thesis
  proof (rule exI[of _ z], unfold reaches_def tends_h_def, intro allI impI)
    fix t :: real assume t: "0<t"
    have p: "0<t/2" using t by simp
    obtain i where high: "\<And>u v. i\<le>u \<Longrightarrow> i\<le>v \<Longrightarrow> s (f (x,u)) (f (x,v)) < t/2"
      using same_high[OF p] by (metis tail_equal_def)
    obtain j where near: "\<And>n. j\<le>n \<Longrightarrow> s (f (x,?m n)) z < t/2" using lim p unfolding tends_h_def by blast
    show "\<exists>N. \<forall>n\<ge>N. s (f (x,n)) z < t"
    proof (intro exI[of _ "max i j"] allI impI)
      fix n assume l: "n\<ge>max i j"
      have a: "s (f (x,n)) (f (x,?m n)) < t/2" by (rule high) (use l m[of n] in auto)
      have b: "s (f (x,?m n)) z<t/2" by (rule near) (use l in auto)
      show "s (f (x,n)) z<t" using schain[of "f (x,n)" z "f (x,?m n)"] a b by linarith
    qed
  qed
qed

lemma three_steps:
  assumes a: "s u v < t/3" and b: "s v w < t/3" and c: "s w z < t/3"
  shows "s u z < t"
  using a b c schain[of u z v] schain[of v z w] by linarith

lemma both_close:
  assumes a: "reaches x u" and b: "reaches y v" and t: "0<t"
  obtains n where "s (f (x,n)) u < t/3" "s (f (y,n)) v < t/3" "k\<le>n"
proof -
  have p: "0<t/3" using t by simp
  obtain i j where aa: "\<And>n. i\<le>n \<Longrightarrow> s (f (x,n)) u < t/3" and bb: "\<And>n. j\<le>n \<Longrightarrow> s (f (y,n)) v < t/3"
    using a b p unfolding reaches_def tends_h_def by blast
  show thesis by (rule that[of "max k (max i j)"], rule aa, simp, rule bb, simp, simp)
qed

theorem recovered_relation:
  assumes a: "reaches x u" and b: "reaches y v"
  shows "tail_equal x y \<longleftrightarrow> s u v = 0"
proof
  assume rel: "tail_equal x y"
  show "s u v = 0"
  proof (rule ccontr)
    assume "s u v \<noteq> 0"
    then have p: "0<s u v" using snn[of u v] by simp
    have t: "0<s u v/3" using p by simp
    obtain k where high: "\<And>n. k\<le>n \<Longrightarrow> s (f (x,n)) (f (y,n)) < s u v/3" using same_high[OF t] rel by blast
    obtain n where i: "s (f (x,n)) u < s u v/3" "s (f (y,n)) v < s u v/3" "k\<le>n"
      by (rule both_close[OF a b p]) (rule that, assumption+)
    have "s u v < s u v" by (rule three_steps[OF _ high[OF i(3)] i(2)], subst sswap, rule i(1))
    then show False by simp
  qed
next
  assume z: "s u v = 0"
  obtain r where p: "0<r" and small: "\<forall>a b. s (f a) (f b)<r \<longrightarrow> levels a b<1"
    using reverse_small[of 1] by auto
  obtain n where i: "s (f (x,n)) u < r/3" "s (f (y,n)) v < r/3"
    by (rule both_close[OF a b p, where k=0]) (rule that, assumption+)
  have mid: "s u v<r/3" using p z by simp
  have "s (f (x,n)) (f (y,n)) < r" by (rule three_steps[OF i(1) mid], subst sswap, rule i(2))
  then show "tail_equal x y" using small far_levels[of x y n n] by force
qed

end
end
