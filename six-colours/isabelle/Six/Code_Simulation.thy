theory Code_Simulation
  imports Code_Realises
begin

section \<open>A finite list of partial matchings encoded by six perfect matchings\<close>

lemma exists_codebook:
  assumes fam: "family L"
  obtains m lab where "codebook L m lab"
proof -
  have f: "finite L" using fam by (simp add: family_def)
  obtain num where num: "num ` L \<subseteq> {..<card L}" "inj_on num L"
    using card_le_inj[of L "{..<card L}", OF f finite_lessThan] by auto
  let ?lab = "\<lambda>p. Suc (num p)"
  have book: "codebook L (Suc (card L)) ?lab"
  proof
    show "family L" by (rule fam)
    show "0<Suc (card L)" by simp
    fix p assume p: "p\<in>L"
    have "num p \<in> {..<card L}" by (rule subsetD[OF num(1) imageI[OF p]])
    then show "0<?lab p \<and> ?lab p < Suc (card L)" by simp
  next
    show "inj_on ?lab L" using num(2) by (auto simp: inj_on_def)
  qed
  show thesis by (rule that[OF book])
qed

theorem six_simulation_periodic:
  assumes fam: "family L"
  shows "\<exists>A B c. proper_six A B \<and> periodic_elsewhere A B \<and> inj c \<and>
      (\<forall>g\<in>hops L. \<exists>h\<in>word_group (six A B). \<forall>x. h (c x) = c (g x))"
proof -
  obtain m lab where book: "codebook L m lab" by (rule exists_codebook[OF fam]) (rule that, assumption)
  interpret P: codebook L m lab by (rule book)
  have s: "proper_six P.wall across_face" by (rule proper_local) (rule P.names_onto)
  show ?thesis
    by (rule exI[of _ P.wall], rule exI[of _ across_face], rule exI[of _ P.represent],
        intro conjI s P.periodic_paint P.represent_inj ballI P.inside_simulation, assumption)
qed

theorem six_simulation:
  assumes "family L"
  shows "\<exists>A B c. proper_six A B \<and> inj c \<and>
      (\<forall>g\<in>hops L. \<exists>h\<in>word_group (six A B). \<forall>x. h (c x) = c (g x))"
  using six_simulation_periodic[OF assms] by (elim exE conjE) (intro exI conjI, assumption+)

end
