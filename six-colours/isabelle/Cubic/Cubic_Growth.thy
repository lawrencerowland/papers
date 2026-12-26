theory Cubic_Growth
  imports Translations
begin

section \<open>A transitive action with two-sided cubic bounds about every centre\<close>

definition generators where "generators = small_shifts \<union> moves lattice_move"

lemma lattice_symmetric: "symmetric_steps (moves lattice_move)"
proof (unfold symmetric_steps_def, intro ballI)
  fix g assume g: "g\<in>moves lattice_move"
  obtain i l where a: "g=lattice_move i l" using g unfolding moves_def by auto
  have b: "inv g = lattice_move i (reverse_ticket l)"
    by (rule inv_unique_comp) (auto simp: a fun_eq_iff lattice_undo
        lattice_undo[of i "reverse_ticket l",simplified])
  have c: "lattice_move i (reverse_ticket l)\<in>moves lattice_move"
    unfolding moves_def by (rule CollectI, rule exI[of _ i], rule exI[of _ "reverse_ticket l"]) simp
  show "bij g \<and> inv g\<in>moves lattice_move" by (rule conjI) (simp only: a lattice_bij, simp only: b c)
qed

lemma generators_symmetric: "symmetric_steps generators"
  using lattice_symmetric small_sym unfolding symmetric_steps_def generators_def by auto

lemma generator_bound:
  assumes h: "g\<in>generators"
  shows "box_step (int (nat budget)) x (g x)"
proof -
  consider "g\<in>small_shifts" | "g\<in>moves lattice_move" using h unfolding generators_def by blast
  then show ?thesis
  proof cases
    case 1
    have a: "1 \<le> budget" by (simp add: budget_def)
    show ?thesis using shifts_bounded[OF 1, of x] a
      by (simp only: box_step_def int_nat_eq budget_nn if_True) linarith
  next
    case 2
    then obtain i l where a: "g=lattice_move i l" unfolding moves_def by auto
    show ?thesis by (simp add: a lattice_bound)
  qed
qed

lemma grid_inner: "grid_box x n \<subseteq> word_ball generators x n"
  by (rule ball_inner_bound) (auto simp: generators_def)

lemma grid_outer: "word_ball generators x n \<subseteq> grid_box x (nat budget*n)"
  by (rule ball_outer_bound) (rule generator_bound, assumption)

lemma uniform_cubic:
 "finite (word_ball generators x n) \<and>
    (2*n+1)^3 \<le> card (word_ball generators x n) \<and>
    card (word_ball generators x n) \<le> (2*(nat budget*n)+1)^3"
proof -
  have f: "finite (word_ball generators x n)" by (rule finite_subset[OF grid_outer grid_box_finite])
  show ?thesis using card_mono[OF f grid_inner] card_mono[OF grid_box_finite grid_outer[of x n]] f by simp
qed

theorem transitive_example:
  "finite generators \<and> symmetric_steps generators \<and> permutation_group (word_group generators) \<and>
    (\<forall>x y. \<exists>g\<in>word_group generators. g x=y) \<and>
    (\<forall>x n. finite (word_ball generators x n) \<and>
       (2*n+1)^3 \<le> card (word_ball generators x n) \<and>
       card (word_ball generators x n) \<le> (2*(nat budget*n)+1)^3) \<and>
    \<not>extensively_amenable (word_group generators)"
proof -
  have f: "finite generators" by (simp add: generators_def small_finite moves_finite)
  have t: "\<exists>g\<in>word_group generators. g x=y" for x y
    by (rule translation_transitive) (simp add: generators_def)
  have a: "moves lattice_move \<subseteq> word_group generators"
    by (rule subsetI, rule word_single) (simp add: generators_def)
  have n: "\<not>extensively_amenable (word_group generators)"
  proof
    assume m: "extensively_amenable (word_group generators)"
    then show False using restrict_mean[OF m a] finite_lattice_moves by simp
  qed
  show ?thesis
    using uniform_cubic f generators_symmetric generated_group[OF generators_symmetric] t n
    by (intro conjI f generators_symmetric generated_group[OF generators_symmetric] allI t n)
      (rule conjunct1[OF uniform_cubic], rule conjunct1[OF conjunct2[OF uniform_cubic]],
         rule conjunct2[OF conjunct2[OF uniform_cubic]])
qed

theorem cubic_counterexample:
  "\<exists>D :: (lattice \<Rightarrow> lattice) set. finite D \<and> symmetric_steps D \<and> permutation_group (word_group D) \<and>
     (\<forall>x y. \<exists>g\<in>word_group D. g x=y) \<and>
     (\<exists>C::nat. \<forall>x n. finite (word_ball D x n) \<and>
        (2*n+1)^3 \<le> card (word_ball D x n) \<and>
        card (word_ball D x n) \<le> (2*(C*n)+1)^3) \<and>
     \<not>extensively_amenable (word_group D)"
proof -
  note t = transitive_example
  note u = t[THEN conjunct2]
  note v = u[THEN conjunct2]
  note w = v[THEN conjunct2]
  note x = w[THEN conjunct2]
  show ?thesis
    by (rule exI[of _ generators], rule conjI[OF conjunct1[OF t]],
        rule conjI[OF conjunct1[OF u]], rule conjI[OF conjunct1[OF v]],
        rule conjI[OF conjunct1[OF w]], rule conjI[OF _ conjunct2[OF x]],
        rule exI[of _ "nat budget"], rule conjunct1[OF x])
qed

end
