theory Lattice_Samples
  imports Push_Laws
begin

section \<open>Restriction to a copy\<close>

lemma move_bij: "bij (move i l)"
  by (rule bij_betw_byWitness[where f'="move i (reverse_ticket l)"])
     (simp_all add: model.undone, metis model.undone reverse_twice)

definition restrict_copy :: "station set \<Rightarrow> nat \<Rightarrow> lattice set \<Rightarrow> station set" where
  "restrict_copy K c S = {x. if valid x then locate c x \<in> S else x\<in>K}"

lemma restrict_copy_simps [simp]:
  "x\<in>restrict_copy K c S \<longleftrightarrow> (if valid x then locate c x\<in>S else x\<in>K)"
  by (simp add: restrict_copy_def)

lemma subset_restrict:
  "locate c ` K \<subseteq> S \<Longrightarrow> K\<subseteq>restrict_copy K c S"
  by auto

lemma finite_restrict:
  assumes k: "finite K" and s: "finite S"
  shows "finite (restrict_copy K c S)"
proof -
  let ?A = "{x. valid x \<and> locate c x \<in> S}"
  have inj: "inj_on (locate c) ?A"
    by (rule inj_onI) (simp only: mem_Collect_eq, elim conjE, rule conjunct2[OF locate_inj], assumption+)
  have "finite (locate c ` ?A)" by (rule finite_subset[OF _ s]) auto
  then have "finite ?A" by (rule finite_imageD[OF _ inj])
  then have "finite (?A\<union>K)" using k by simp
  then show ?thesis by (rule finite_subset[rotated]) (auto split: if_splits)
qed

lemma restrict_commutes:
  "restrict_copy K c (lattice_move i l ` S) = move i l ` restrict_copy K c S"
proof (rule set_eqI)
  fix y
  obtain x where r: "y=move i l x" using surjD[OF bij_is_surj[OF move_bij[of i l]], of y] by auto
  have "move i l x \<in> restrict_copy K c (lattice_move i l ` S) \<longleftrightarrow> x\<in>restrict_copy K c S"
  proof (cases "valid x")
    case True
    then show ?thesis
      by (simp add: valid_image move_on_copy[OF True, symmetric] inj_image_mem_iff[OF bij_is_inj[OF lattice_bij]])
  next
    case False then show ?thesis by (simp add: off_valid)
  qed
  then show "y \<in> restrict_copy K c (lattice_move i l ` S) \<longleftrightarrow> y \<in> move i l ` restrict_copy K c S"
    by (simp only: r inj_image_mem_iff[OF bij_is_inj[OF move_bij]])
qed

theorem lattice_test_fails: "\<not> allows_samples (moves lattice_move)"
proof
  assume ext: "allows_samples (moves lattice_move)"
  have "allows_samples (moves move)"
    unfolding allows_samples_def
  proof (intro allI impI)
    fix K::"station set" and e::real
    assume k: "finite K" and e: "0<e"
    let ?f = "restrict_copy K 0"
    obtain W p where a: "sample W p"
      and support: "\<And>s. s\<in>W \<Longrightarrow> finite s \<and> locate 0 ` K\<subseteq>s"
      and tests: "\<And>g V. g\<in>moves lattice_move \<Longrightarrow> finite V \<Longrightarrow> (\<Sum>s\<in>V. abs (p s - p (g ` s))) \<le> e"
      by (rule sample_witness[OF ext finite_imageI[OF k] e]) (rule that, assumption+)
    interpret P: sample W p by (rule a)
    have push_ok: "finite s \<and> K\<subseteq>s" if s: "s\<in>?f ` W" for s
    proof -
      obtain S where S: "S\<in>W" "s=?f S" using s by auto
      show ?thesis by (simp only: S(2), intro conjI finite_restrict k subset_restrict)
        (use support[OF S(1)] in auto)
    qed
    have transferred: "(\<Sum>s\<in>V. abs (P.push ?f s - P.push ?f (g ` s))) \<le> e"
      if g: "g\<in>moves move" and V: "finite V" for g V
    proof -
      obtain i l where h: "g=move i l" using g unfolding moves_def by auto
      have m: "lattice_move i l \<in> moves lattice_move" unfolding moves_def by (rule CollectI, rule exI[of _ i], rule exI[of _ l], simp)
      show ?thesis
        unfolding h
        by (rule P.mapped_contraction[where g="image (lattice_move i l)",
           OF image_bij[OF lattice_bij] bij_is_inj[OF image_bij[OF move_bij]] _ _ V])
           (rule restrict_commutes, rule tests[OF m], assumption)
    qed
    show "\<exists>U q. sample U q \<and> (\<forall>s\<in>U. finite s \<and> K\<subseteq>s) \<and>
       (\<forall>g\<in>moves move. \<forall>V. finite V \<longrightarrow> (\<Sum>s\<in>V. abs (q s - q (g ` s))) \<le> e)"
      by (rule exI[of _ "?f ` W"], rule exI[of _ "P.push ?f"],
          intro conjI P.pushed_sample ballI allI impI transferred)
         (rule conjunct1[OF push_ok], assumption, rule conjunct2[OF push_ok], assumption)
  qed
  then show False using tree_obstruction by simp
qed

theorem finite_counterexample:
  "finite (moves lattice_move) \<and> moves lattice_move \<subseteq> wobbling \<and>
     \<not> allows_samples (moves lattice_move)"
  by (intro conjI moves_finite wobbling_subfamily lattice_test_fails)

end
