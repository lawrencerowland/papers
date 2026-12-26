theory Exact_Grid
  imports Grid_Words Code_Simulation Route_Obstruction
begin

section \<open>A properly edge-coloured cubic lattice\<close>

theorem six_colours:
  "\<exists>A B. proper_six A B \<and> periodic_elsewhere A B \<and>
      \<not> extensively_amenable (word_group (encoded ` six A B))"
proof -
  obtain L where l: "family L" "\<not>extensively_amenable (hops L)"
    using matching_family_exists by auto
  obtain A B c where a: "proper_six A B" "periodic_elsewhere A B" "inj c"
    "\<forall>g\<in>hops L. \<exists>h\<in>word_group (six A B). \<forall>x. h (c x) = c (g x)"
    using six_simulation_periodic[OF l(1)] by (elim exE conjE) (rule that, assumption+)
  show ?thesis
    by (rule exI[of _ A], rule exI[of _ B], intro conjI a(1) a(2)
         encoded_obstruction[OF l a(1) a(3) a(4)])
qed

theorem simple_grid:
  "\<exists>D::gm set. finite D \<and> card D=6 \<and> (\<forall>g\<in>D. \<forall>x. g (g x)=x) \<and>
    (\<forall>x. (\<lambda>g. g x) ` D={x(i:=x i+r)|i r. r=1 \<or> r= -1}) \<and>
    permutation_group (word_group D) \<and>
    (\<forall>x y. \<exists>g\<in>word_group D. g x=y) \<and> \<not>extensively_amenable (word_group D)"
proof -
  obtain A B where a: "proper_six A B" "\<not>extensively_amenable (word_group (encoded ` six A B))"
    using six_colours by (elim exE conjE) (rule that, assumption+)
  let ?D = "encoded ` six A B"
  have l: "grid_labelling ?D" by (rule support_size[OF a(1)])
  note facts = l[unfolded grid_labelling_def neighbours_def stride_def]
  show ?thesis
    by (rule exI[of _ ?D], insert facts, (erule conjE)+,
        intro conjI, assumption+, rule generated_group[OF exact_sym[OF l]],
        intro allI transitive_six[OF l], rule a(2))
qed

end
