theory Mean_To_Samples
  imports Uniform_Samples
begin

section \<open>The implication from the usual invariant mean formulation\<close>

theorem mean_supplies_samples:
  fixes D :: "('x \<Rightarrow> 'x) set"
  assumes d: "finite D" and g: "\<And>g. g\<in>D \<Longrightarrow> bij g"
    and mean: "extensively_amenable D"
  shows "allows_samples D"
  unfolding allows_samples_def
proof (intro allI impI)
  fix K::"'x set" and e::real
  assume k: "finite K" and e: "0<e"
  obtain mu where m: "extensive_mean D mu" using mean unfolding extensively_amenable_def by auto
  have r: "1 < 1+e/2" using e by simp
  let ?X = "expands (insert id D)"
  obtain W where a: "W\<subseteq>cone K" and f: "finite W"
      and small: "real (card (?X W)) < (1+e/2)*real (card W)"
    by (rule small_expansion[OF d k r _ m], rule g, assumption, rule that, assumption+)
  have pos: "0<real (card W)" using small by (cases "card W = 0") auto
  have w: "W\<noteq>{}" using pos by auto
  have u: "finite (?X W)" by (intro expands_finite f finite.insertI d)
  have subset: "W\<subseteq>?X W" unfolding expands_Un by simp
  have var: "(\<Sum>s\<in>V. abs (equiprobable W s - equiprobable W (j ` s))) \<le> e"
    if j: "j\<in>D" and v: "finite V" for j V
  proof -
    have ju: "image j ` W\<subseteq>?X W"
    proof (rule image_subsetI)
      fix s assume s: "s\<in>W"
      show "j ` s\<in>?X W"
        by (subst expands_iff, rule bexI[where x=j], rule bexI[where x=s]) (simp_all add: j s)
    qed
    have "(\<Sum>s\<in>V. abs (equiprobable W s - equiprobable W (j ` s))) \<le>
        (2 * real (card (?X W)) - 2 * real (card W)) / real (card W)"
      by (rule sample_variation[OF v u image_inj[OF bij_is_inj[OF g[OF j]]] subset ju])
    also have "\<dots> \<le> e" using small by (simp only: pos_divide_le_eq[OF pos] distrib_right)
    finally show ?thesis .
  qed
  show "\<exists>W p. sample W p \<and> (\<forall>s\<in>W. finite s \<and> K\<subseteq>s) \<and>
    (\<forall>g\<in>D. \<forall>V. finite V \<longrightarrow> (\<Sum>s\<in>V. abs (p s - p (g ` s))) \<le> e)"
    by (rule exI[of _ W], rule exI[of _ "equiprobable W"], intro conjI uniform_sample[OF f w]
        ballI allI impI var) (use a in \<open>auto simp: cone_def\<close>)
qed

lemma restrict_mean:
  assumes "extensively_amenable G" "D\<subseteq>G"
  shows "extensively_amenable D"
proof -
  obtain mu where h: "extensive_mean G mu" using assms(1) unfolding extensively_amenable_def by auto
  show ?thesis unfolding extensively_amenable_def
    by (rule exI[of _ mu]) (use h assms(2) in \<open>auto simp: extensive_mean_def\<close>)
qed

theorem finite_lattice_moves:
  "finite (moves lattice_move) \<and> moves lattice_move \<subseteq> wobbling \<and>
      \<not> extensively_amenable (moves lattice_move)"
proof -
  have b: "bij g" if "g\<in>moves lattice_move" for g using that by (auto simp: moves_def lattice_bij)
  have neg: "\<not> extensively_amenable (moves lattice_move)"
  proof
    assume m: "extensively_amenable (moves lattice_move)"
    have "allows_samples (moves lattice_move)" by (rule mean_supplies_samples[OF moves_finite _ m]) (rule b, assumption)
    then show False using lattice_test_fails by simp
  qed
  show ?thesis by (intro conjI moves_finite wobbling_subfamily neg)
qed

theorem cubic_obstruction: "\<not> extensively_amenable wobbling"
  using finite_lattice_moves restrict_mean[OF _ wobbling_subfamily] by auto

end
