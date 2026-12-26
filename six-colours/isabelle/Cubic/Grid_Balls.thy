theory Grid_Balls
  imports Word_Balls
begin

section \<open>Uniform ball bounds including a lower bound\<close>

definition grid_box :: "lattice \<Rightarrow> nat \<Rightarrow> lattice set" where
  "grid_box x n =
      {fst x - int n..fst x + int n} \<times>
      {fst (snd x) - int n..fst (snd x) + int n} \<times>
      {snd (snd x) - int n..snd (snd x) + int n}"

lemma grid_box_iff:
  "y \<in> grid_box x n \<longleftrightarrow> box_step (int n) x y"
  by (cases x, cases y) (auto simp: grid_box_def box_step_def abs_le_iff)

lemma grid_box_finite [simp]: "finite (grid_box x n)"
  by (simp add: grid_box_def)

lemma grid_box_size [simp]: "card (grid_box x n) = (2*n+1)^3"
proof -
  have a: "nat ((u+int n)-(u-int n)+1)=2*n+1" for u::int
    by (subst nat_eq_iff) (simp_all add: algebra_simps)
  show ?thesis by (simp only: grid_box_def card_cartesian_product card_atLeastAtMost_int a
    power3_eq_cube mult.assoc)
qed

lemma box_triangle:
  "box_step r x y \<Longrightarrow> box_step t y z \<Longrightarrow> box_step (r+t) x z"
  by (simp only: box_step_def abs_le_iff) linarith

lemma bounded_path:
  fixes D :: "(lattice \<Rightarrow> lattice) set"
  assumes b: "\<And>g x. g\<in>D \<Longrightarrow> box_step (int B) x (g x)"
    and w: "set w\<subseteq>D"
  shows "box_step (int B * int (length w)) x (fold id w x)"
  using w
proof (induction w arbitrary: x)
  case Nil show ?case by (simp add: box_step_def)
next
  case (Cons g w)
  have a: "g\<in>D" "set w\<subseteq>D" using Cons.prems by auto
  show ?case using box_triangle[OF b[OF a(1),of x] Cons.IH[OF a(2),of "g x"]]
    by (simp add: algebra_simps)
qed

lemma ball_outer_bound:
  fixes D :: "(lattice \<Rightarrow> lattice) set"
  assumes b: "\<And>g x. g\<in>D \<Longrightarrow> box_step (int B) x (g x)"
  shows "word_ball D x n \<subseteq> grid_box x (B*n)"
proof
  fix y assume "y\<in>word_ball D x n"
  then obtain w where w: "set w \<subseteq> D" "length w \<le> n" "y = fold id w x" by (rule word_ballE)
  have a: "int B * int (length w) \<le> int B * int n" by (intro mult_left_mono) (simp_all add: w)
  have v: "box_step (int B * int (length w)) x (fold id w x)"
    by (rule bounded_path[OF _ w(1)]) (rule b, assumption)
  show "y\<in>grid_box x (B*n)"
    using v a
    by (simp only: grid_box_iff of_nat_mult w(3) box_step_def) linarith
qed

end
