theory Same_Grid
  imports Exact_Grid Regular_End
begin

section \<open>The same six neighbours, with agreement outside the octant\<close>

type_synonym button = "ax \<times> bool"

definition layout where
  "layout A B (j::button) = encoded (if snd j then A (fst j) else B (fst j))"

lemma layout_image: "range (layout A B) = encoded ` six A B"
proof -
  have a: "range (\<lambda>j::button. if snd j then A (fst j) else B (fst j)) = six A B"
  proof (rule set_eqI)
    fix g
    show "g\<in>range (\<lambda>j::button. if snd j then A (fst j) else B (fst j)) \<longleftrightarrow> g\<in>six A B"
      by (auto simp: image_iff six_def split: if_splits)
  qed
  show ?thesis by (simp only: a[symmetric] image_image layout_def[abs_def])
qed

abbreviation standard :: "button \<Rightarrow> gm" where
  "standard \<equiv> layout (local_bit (\<lambda>_. id)) across_face"

lemma standard_six: "proper_six (local_bit (\<lambda>_. id)) across_face"
  by (rule proper_local) simp

lemma regular_action: "extensively_amenable (word_group (range standard))"
  by (simp only: layout_image, rule route_word_action[OF regular_good subset_refl])

lemma same_outside:
  assumes p: "periodic_elsewhere A B" and o: "x\<notin>oct"
  shows "layout A B j x = standard j x"
proof -
  have a: "fst (pack_cell x) \<notin> oct"
    using o by (auto simp: pack_cell_def oct_def)
  obtain c b where e: "pack_cell x=(c,b)" by (cases "pack_cell x") auto
  have k: "c\<notin>oct" using a by (simp add: e)
  have t: "A i (c,b)=local_bit (\<lambda>_. id) i (c,b)" for i
    using p k by (simp add: periodic_elsewhere_def)
  have eq: "B=across_face" using p by (simp add: periodic_elsewhere_def)
  show ?thesis by (simp add: layout_def encoded_def e t eq split: if_splits)
qed

lemma six_buttons: "card (UNIV::button set) = 6"
  by (simp only: card_pair_space label_grid_size card_UNIV_bool)

definition board :: "(button \<Rightarrow> gm) \<Rightarrow> bool" where
  "board U \<longleftrightarrow> (\<forall>j x. U j (U j x)=x) \<and>
     (\<forall>x. bij_betw (\<lambda>j. U j x) UNIV (neighbours x)) \<and>
     permutation_group (word_group (range U)) \<and>
     (\<forall>x y. \<exists>g\<in>word_group (range U). g x=y)"

lemma board_intro:
  assumes l: "grid_labelling (range U)"
  shows "board U"
proof -
  have k: "\<And>j x. U j (U j x)=x"
    using l unfolding grid_labelling_def by (simp only: Ball_def, elim conjE) (meson rangeI)
  have m: "range (\<lambda>j. U j x) = neighbours x" for x
    using l[unfolded grid_labelling_def, THEN conjunct2, THEN conjunct2,
      THEN conjunct2, THEN spec, of x] by (simp only: image_image)
  have b: "bij_betw (\<lambda>j. U j x) UNIV (neighbours x)" for x
    by (simp only: bij_betw_def m, rule conjI, rule eq_card_imp_inj_on)
      (simp_all only: finite_UNIV m six_neighbours six_buttons)
  show ?thesis unfolding board_def by (intro conjI allI k b
    generated_group[OF exact_sym[OF l]] transitive_six[OF l])
qed

theorem same_grid:
  "\<exists>U V. board U \<and> board V \<and> (\<forall>x. x\<notin>oct \<longrightarrow> (\<forall>j. U j x=V j x)) \<and>
    extensively_amenable (word_group (range U)) \<and>
    \<not>extensively_amenable (word_group (range V))"
proof -
  obtain A B where a: "proper_six A B" "periodic_elsewhere A B"
    "\<not>extensively_amenable (word_group (encoded ` six A B))"
    using six_colours by (elim exE conjE) (rule that, assumption+)
  have u: "board standard" by (rule board_intro, subst layout_image, rule support_size[OF standard_six])
  have v: "board (layout A B)" by (rule board_intro, subst layout_image, rule support_size[OF a(1)])
  have eq: "standard j x=layout A B j x" if "x\<notin>oct" for j x
    by (rule same_outside[OF a(2) that, symmetric])
  have bad: "\<not>extensively_amenable (word_group (range (layout A B)))" by (simp only: layout_image a(3) not_False_eq_True)
  show ?thesis by (rule exI[of _ standard], rule exI[of _ "layout A B"],
      intro conjI u v regular_action bad allI impI, rule eq, assumption)
qed

end
