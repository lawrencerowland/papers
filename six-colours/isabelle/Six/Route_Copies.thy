theory Route_Copies
  imports Route_Residues
begin

section \<open>Interleaving two copies in the first coordinate\<close>

fun main_site :: "lattice \<Rightarrow> grid" where
  "main_site x Ax=2*fst x"
| "main_site x Ay=fst (snd x)"
| "main_site x Az=snd (snd x)"

fun spare_site :: "lattice \<Rightarrow> grid" where
  "spare_site x Ax=2*fst x+1"
| "spare_site x Ay=fst (snd x)"
| "spare_site x Az=snd (snd x)"

lemma main_injection: "inj main_site"
proof (rule injI)
  fix x y assume e: "main_site x=main_site y"
  show "x=y" using fun_cong[OF e,of Ax] fun_cong[OF e,of Ay] fun_cong[OF e,of Az]
    by (simp add: prod_eq_iff)
qed

lemma spare_injection: "inj spare_site"
proof (rule injI)
  fix x y assume e: "spare_site x=spare_site y"
  show "x=y" using fun_cong[OF e,of Ax] fun_cong[OF e,of Ay] fun_cong[OF e,of Az]
    by (simp add: prod_eq_iff)
qed

lemma main_ne_spare: "main_site x\<noteq>spare_site y"
proof
  assume e: "main_site x=spare_site y"
  have "even (main_site x Ax) = even (spare_site y Ax)" by (simp only: e)
  then show False by simp
qed

definition placed :: "lattice set" where
  "placed = {z. \<exists>c x. valid x \<and> z=locate c x}"

lemma placed_oct:
  assumes "z\<in>placed"
  shows "main_site z \<in> oct" "spare_site z \<in> oct"
proof -
  obtain c x where e: "z=locate c x" using assms unfolding placed_def by auto
  have h: "0\<le>main_site z i \<and> 0\<le>spare_site z i" for i by (cases i) (simp_all add: e locate_def)
  show "main_site z \<in> oct" "spare_site z \<in> oct" unfolding oct_def using h by auto
qed

lemma placed_stable:
  assumes z: "z\<in>placed"
  shows "lattice_move i l z\<in>placed"
proof -
  obtain c x where a: "valid x" "z=locate c x" using z unfolding placed_def by auto
  show ?thesis unfolding placed_def
    by (rule CollectI, rule exI[of _ c], rule exI[of _ "move i l x"])
       (simp add: a valid_image move_on_copy)
qed

lemma placed_fix: "z\<notin>placed \<Longrightarrow> lattice_move i l z=z"
  by (cases rule: copy_or_fixed[of z]) (unfold placed_def, blast, simp)

lemma doubled_distance:
  assumes b: "box_step budget x y"
  shows "abs (spare_site y i - main_site x i)<2*budget+2"
  using b budget_nn by (cases i) (simp_all add: box_step_def abs_le_iff abs_less_iff)

lemma route_doubled:
  assumes inj: "inj f" and cl: "\<And>z. z\<in>placed \<Longrightarrow> f z\<in>placed"
    and bound: "\<And>z. box_step budget z (f z)"
  shows "routable_pairs placed main_site (spare_site \<circ> f)"
proof -
  have r: "0<2*budget+2" using budget_nn by linarith
  have h: "inj_on (spare_site \<circ> f) placed"
    by (rule inj_onI, simp only: comp_apply inj_eq[OF spare_injection] inj_eq[OF inj])
  have d: "main_site ` placed \<inter> (spare_site \<circ> f) ` placed={}"
    by (auto simp: main_ne_spare)
  show ?thesis
    by (rule bounded_pairs[OF r _ _ h d], simp only: comp_apply doubled_distance[OF bound],
        rule inj_on_subset[OF main_injection], simp, rule image_subsetI, rule placed_oct(1), assumption,
        rule image_subsetI, simp only: comp_apply, rule placed_oct(2), rule cl, assumption)
qed

end
