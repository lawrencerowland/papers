theory Isolated_Levels
  imports Complex_Main
begin

section \<open>A genuine ultrametric whose missing limits remember eventual equality\<close>

type_synonym rows = "nat \<Rightarrow> nat \<Rightarrow> bool"
type_synonym mark = "rows \<times> nat"

definition tail_equal :: "rows \<Rightarrow> rows \<Rightarrow> bool" where
  "tail_equal x y \<longleftrightarrow> (\<exists>a. \<forall>i\<ge>a. x i = y i)"

definition height_of :: "nat \<Rightarrow> real" where
  "height_of n = inverse (real (Suc n))"

definition levels :: "mark \<Rightarrow> mark \<Rightarrow> real" where
  "levels a b = (if a=b then 0 else if tail_equal (fst a) (fst b)
     then max (height_of (snd a)) (height_of (snd b)) else 1)"

lemma height_pos: "0 < height_of n" by (simp add: height_of_def)
lemma height_unit: "height_of n \<le> 1" by (simp add: height_of_def inverse_eq_divide divide_le_eq)
lemma height_down: "m\<le>n \<Longrightarrow> height_of n \<le> height_of m"
  by (simp add: height_of_def le_imp_inverse_le)

lemma heights_arbitrary:
  assumes p: "0<t"
  shows "\<exists>N. \<forall>m\<ge>N. height_of m < t"
proof -
  obtain N where "height_of N<t" using reals_Archimedean[OF p] unfolding height_of_def by blast
  then show ?thesis using height_down by (meson le_less_trans)
qed

lemma tail_trans: "tail_equal x y \<Longrightarrow> tail_equal y z \<Longrightarrow> tail_equal x z"
  proof -
  assume "tail_equal x y" "tail_equal y z"
  then obtain a b where p: "\<forall>i\<ge>a. x i=y i" "\<forall>i\<ge>b. y i=z i" unfolding tail_equal_def by blast
  show ?thesis unfolding tail_equal_def by (rule exI[of _ "max a b"]) (use p in auto)
qed

lemma levels_diag [simp]: "levels a a=0" by (simp add: levels_def)

lemma levels_sym: "levels a b = levels b a"
proof -
  have eq: "tail_equal (fst a) (fst b) = tail_equal (fst b) (fst a)"
    by (auto simp: tail_equal_def eq_commute)
  show ?thesis by (auto simp: levels_def eq max.commute)
qed

lemma levels_unit: "levels a b \<le> 1" by (simp add: levels_def height_unit)
lemma levels_nonneg: "0 \<le> levels a b" using height_pos[of "snd a"] by (auto simp: levels_def)
lemma isolation: "a\<noteq>b \<Longrightarrow> height_of (snd a) \<le> levels a b"
  by (simp add: levels_def height_unit)

theorem isolated_ultrametric:
  "levels a b = 0 \<longleftrightarrow> a=b"
  "levels a c \<le> max (levels a b) (levels b c)"
proof -
  show "levels a b = 0 \<longleftrightarrow> a=b" using isolation[of a b] height_pos[of "snd a"] by (cases "a=b") auto
  show "levels a c \<le> max (levels a b) (levels b c)"
  proof (cases "a=b \<or> b=c")
    case True
    then show ?thesis by auto
  next
    case False
    then have h: "height_of (snd a) \<le> levels a b" "height_of (snd c) \<le> levels b c"
      using isolation[of a b] isolation[of c b] levels_sym[of c b] by auto
    show ?thesis
    proof (cases "tail_equal (fst a) (fst b) \<and> tail_equal (fst b) (fst c)")
      case True
      have ac: "tail_equal (fst a) (fst c)" using True tail_trans by blast
      have "levels a c \<le> max (height_of (snd a)) (height_of (snd c))"
        using ac height_pos[of "snd a"] by (auto simp: levels_def)
      then show ?thesis using max.mono[OF h] by (rule order_trans)
    next
      case no: False
      have "levels a b=1 \<or> levels b c=1" using False no by (auto simp: levels_def)
      then show ?thesis using levels_unit[of a c] by (auto simp: le_max_iff_disj)
    qed
  qed
qed

lemma close_levels:
  assumes e: "tail_equal x y" and a: "height_of i<t" and b: "height_of j<t"
  shows "levels (x,i) (y,j)<t"
  using e a b height_pos[of i] by (auto simp: levels_def)

lemma far_levels: "\<not>tail_equal x y \<Longrightarrow> levels (x,i) (y,j)=1"
  by (auto simp: levels_def tail_equal_def)
end
