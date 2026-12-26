theory Bounded_Motion
  imports Nearby
begin

definition nominal :: "link \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> station" where
  "nominal e k b = (fst e,snd e,k,b)"

lemma site_near:
  assumes e: "e\<in>E"
  shows "near 2 (site e k b) (nominal e k b)"
proof (cases "k=0")
  case False then show ?thesis by (simp add: site_def nominal_def)
next
  case True
  have "near 2 (base (end_at e b)) (base (fst e))"
    using near_comm[OF edge_near[OF e]] by (cases b) (simp_all add: end_at_def)
  moreover have a: "altitude (base (fst e)) = altitude (nominal e 0 b)"
      "\<And>h c. plane h c (base (fst e)) = plane h c (nominal e 0 b)"
    by (cases e, auto simp: base_def nominal_def track_def)+
  ultimately show ?thesis by (simp only: site_def True if_True simp_thms near_def a)
qed

lemma nominal_near:
  assumes t: "t \<le> Suc k" and k: "k \<le> Suc t"
  shows "near 1 (nominal e t b) (nominal e k c)"
  using t k by (cases e) (auto simp: near_def nominal_def track_def)

lemma move_near:
  "near 5 x (move i l x)"
proof (cases rule: model.on_or_idle[where i=i and x=x])
  assume "\<And>k. move i k x=x" then show ?thesis by simp
next
  fix e t b
  assume a: "e\<in>E" "tone e=i" "t\<le>length (past e)" "x=site e t b"
  let ?k = "model.to_slot e t l"
  let ?c = "model.to_side e t l b"
  have p: "near 2 (site e t b) (nominal e t b)" by (rule site_near[OF a(1)])
  have q: "near 1 (nominal e t b) (nominal e ?k ?c)"
    by (rule nominal_near[OF advance_lower advance_upper])
  have r: "near 2 (nominal e ?k ?c) (site e ?k ?c)"
    by (rule near_comm[OF site_near[OF a(1)]])
  show ?thesis using near_add[OF near_add[OF p q] r]
    by (simp only: a(4) model.step_on[OF a(1-3)]) simp
qed

definition box_step :: "int \<Rightarrow> lattice \<Rightarrow> lattice \<Rightarrow> bool" where
  "box_step r x y \<longleftrightarrow> abs (fst x - fst y) \<le> r \<and> abs (fst (snd x) - fst (snd y)) \<le> r \<and>
     abs (snd (snd x) - snd (snd y)) \<le> r"

definition budget :: int where
  "budget = int (6 * factorN + 5)"

lemma budget_nn [simp]: "0\<le>budget" by (simp add: budget_def)
lemma box_step_idle [simp]: "box_step budget x x" by (simp add: box_step_def)

lemma plane_budget:
  assumes "near 5 x y"
  shows "abs (int (plane b c x) - int (plane b c y)) \<le> budget"
proof -
  have "plane b c x \<le> plane b c y + 5 \<and> plane b c y \<le> plane b c x + 5"
    using assms unfolding near_def by blast
  then show ?thesis by (simp add: budget_def abs_le_iff)
qed

lemma height_side:
  assumes norm: "near 5 x y" and x: "valid x"
  shows "factorN * altitude x + tag c x \<le> factorN * altitude y + tag c y + (6 * factorN + 5)"
proof -
  have a: "altitude x \<le> altitude y + 5" using norm by (simp add: near_def)
  have b: "factorN * altitude x \<le> factorN * altitude y + 5*factorN"
    using mult_le_mono2[OF a, of factorN] by (simp add: distrib_left mult.commute)
  show ?thesis using b tag_bound[OF x, of c] by linarith
qed

lemma located_move:
  assumes x: "valid x"
  shows "box_step budget (locate c x) (locate c (move i l x))"
proof -
  let ?y = "move i l x"
  have y: "valid ?y" by (simp add: valid_image x)
  have n: "near 5 x ?y" by (rule move_near)
  have a: "abs (int (factorN * altitude x + tag c x) -
            int (factorN * altitude ?y + tag c ?y)) \<le> budget"
    using of_nat_mono[OF height_side[OF n x, of c], where 'a=int]
          of_nat_mono[OF height_side[OF near_comm[OF n] y, of c], where 'a=int]
    by (simp only: budget_def of_nat_add abs_le_iff) linarith
  show ?thesis unfolding box_step_def locate_def
    by (simp only: fst_conv snd_conv, intro conjI plane_budget[OF n] a)
qed

end
