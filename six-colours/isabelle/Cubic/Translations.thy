theory Translations
  imports Grid_Balls
begin

section \<open>Adding the unit translations\<close>

definition shift3 :: "lattice \<Rightarrow> lattice \<Rightarrow> lattice" where
  "shift3 t x = (fst x + fst t, fst (snd x) + fst (snd t), snd (snd x) + snd (snd t))"

definition negative3 :: "lattice \<Rightarrow> lattice" where
  "negative3 t = (-fst t, -fst (snd t), -snd (snd t))"

definition small_shifts where "small_shifts = shift3 ` grid_box (0,0,0) 1"

lemma small_finite: "finite small_shifts" by (simp add: small_shifts_def)

lemma small_sym: "symmetric_steps small_shifts"
proof (unfold symmetric_steps_def, intro ballI)
  fix g assume g: "g\<in>small_shifts"
  obtain t where t: "t \<in> grid_box (0,0,0) 1" "g=shift3 t" using g unfolding small_shifts_def by auto
  let ?h = "shift3 (negative3 t)"
  have v: "negative3 t \<in> grid_box (0,0,0) 1" using t by (simp add: grid_box_iff box_step_def negative3_def)
  have b: "bij g"
    by (rule bij_betw_byWitness[where f'="?h"]) (simp_all add: t shift3_def negative3_def)
  have a: "inv g = ?h" by (rule inv_unique_comp) (auto simp: t shift3_def negative3_def fun_eq_iff)
  show "bij g \<and> inv g \<in> small_shifts" by (intro conjI b, simp only: a small_shifts_def, rule imageI[OF v])
qed

lemma shifts_bounded:
  "g\<in>small_shifts \<Longrightarrow> box_step 1 x (g x)"
  by (auto simp: small_shifts_def grid_box_iff box_step_def shift3_def)

definition approach :: "int \<Rightarrow> int \<Rightarrow> int" where
  "approach x y = (if x<y then 1 else if y<x then -1 else 0)"

lemma approach_le_one: "abs (approach x y) \<le> 1" by (simp add: approach_def)
lemma approach_closer:
  "abs (x-y) \<le> int (Suc n) \<Longrightarrow> abs ((x+approach x y)-y) \<le> int n"
  by (auto simp: approach_def abs_le_iff)

definition head_toward :: "lattice \<Rightarrow> lattice \<Rightarrow> lattice" where
  "head_toward x y = (approach (fst x) (fst y), approach (fst (snd x)) (fst (snd y)),
      approach (snd (snd x)) (snd (snd y)))"

lemma unit_part: "shift3 (head_toward x y)\<in>small_shifts"
  by (simp add: small_shifts_def, rule imageI) (simp add: grid_box_iff box_step_def head_toward_def approach_le_one)

lemma residual_box:
  "y\<in>grid_box x (Suc n) \<Longrightarrow> y\<in>grid_box (shift3 (head_toward x y) x) n"
  by (simp only: grid_box_iff box_step_def shift3_def head_toward_def fst_conv snd_conv)
     (elim conjE, intro conjI approach_closer, assumption+)

lemma ball_inner_bound:
  assumes s: "small_shifts\<subseteq>D"
  shows "grid_box x n \<subseteq> word_ball D x n"
proof (induction n arbitrary: x)
  case 0
  have "grid_box x 0 = {x}" by (cases x, simp add: grid_box_def)
  moreover have "x\<in>word_ball D x 0" by (rule word_ballI[where w="[]"]) simp_all
  ultimately show ?case by auto
next
  case (Suc n)
  show ?case
  proof
    fix y assume v: "y\<in>grid_box x (Suc n)"
    let ?g = "shift3 (head_toward x y)"
    have step: "?g\<in>D" using unit_part s by blast
    have a: "?g x\<in>word_ball D x 1" by (rule word_ballI[where w="[?g]"]) (simp_all add: step)
    have b: "y\<in>word_ball D (?g x) n" by (rule subsetD[OF Suc.IH residual_box[OF v]])
    show "y\<in>word_ball D x (Suc n)" using compose_paths[OF a b] by simp
  qed
qed

lemma some_box: "\<exists>n. y\<in>grid_box x n"
proof -
  let ?u = "abs (fst x - fst y)"
  let ?v = "abs (fst (snd x) - fst (snd y))"
  let ?w = "abs (snd (snd x) - snd (snd y))"
  show ?thesis
    by (rule exI[of _ "nat (?u + ?v + ?w)"], simp only: grid_box_iff box_step_def int_nat_eq, split if_splits) linarith+
qed

lemma translation_transitive:
  assumes a: "small_shifts\<subseteq>D"
  shows "\<exists>g\<in>word_group D. g x = y"
proof -
  obtain n where v: "y\<in>grid_box x n" using some_box[of y x] by (elim exE) (rule that, assumption)
  obtain w where w: "set w \<subseteq> D" "length w \<le> n" "y = fold id w x"
    by (rule word_ballE[OF subsetD[OF ball_inner_bound[OF a] v]]) (rule that, assumption+)
  show ?thesis by (rule bexI[OF _ word_in[OF w(1)]]) (simp only: w(3))
qed

end
