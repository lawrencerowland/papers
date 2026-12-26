theory Route_Obstruction
  imports Route_Copies
begin

section \<open>Transferring the finite obstruction to nearest-neighbour matchings\<close>

lemma route_lift:
  assumes g: "g\<in>moves lattice_move"
  shows "\<exists>h. routed h \<and> bij h \<and> (\<forall>z. h (main_site z)=main_site (g z))"
proof -
  obtain i l where eq: "g=lattice_move i l" using g unfolding moves_def by auto
  have p: "routable_pairs placed main_site spare_site"
    using route_doubled[where f=id] by simp
  have q: "routable_pairs placed main_site (spare_site \<circ> g)"
    by (subst eq, rule route_doubled[OF bij_is_inj[OF lattice_bij]])
       (rule placed_stable, assumption, rule lattice_bound)
  obtain h where h: "routed h" "swaps_at placed main_site spare_site h"
    using p unfolding routable_pairs_def by auto
  obtain k where k: "routed k" "swaps_at placed main_site (spare_site \<circ> g) k"
    using q unfolding routable_pairs_def by auto
  have lift: "(h \<circ> k) (main_site z)=main_site (g z)" for z
  proof (cases "z\<in>placed")
    case True
    have a: "g z \<in> placed" by (subst eq, rule placed_stable[OF True])
    show ?thesis by (simp only: comp_apply swap_at_a[OF k(2) True] swap_at_b[OF h(2) a])
  next
    case False
    have a: "main_site z\<notin>main_site ` placed"
      by (simp only: inj_image_mem_iff[OF main_injection] False not_False_eq_True)
    have b: "main_site z\<notin>spare_site ` placed" "main_site z\<notin>(spare_site \<circ> g) ` placed"
      by (auto simp: image_iff main_ne_spare)
    have idle: "g z=z" by (subst eq, rule placed_fix[OF False])
    show ?thesis by (simp only: comp_apply swap_away[OF k(2) a b(2)] swap_away[OF h(2) a b(1)] idle)
  qed
  show ?thesis
    by (rule exI[of _ "h \<circ> k"], intro conjI routed_comp[OF h(1) k(1)]
      bij_comp[OF swap_bij[OF k(2)] swap_bij[OF h(2)]] allI lift)
qed

lemma routed_model:
  obtains L where "family L" "\<not>extensively_amenable (hops L)"
    "\<forall>g\<in>moves lattice_move. \<exists>h\<in>word_group (hops L). \<forall>z. h (main_site z)=main_site (g z)"
proof -
  let ?D="moves lattice_move"
  have h: "\<forall>g\<in>?D. \<exists>h. routed h \<and> bij h \<and> (\<forall>z. h (main_site z)=main_site (g z))"
    by (intro ballI, rule route_lift, assumption)
  obtain f where f: "\<forall>g\<in>?D. routed (f g) \<and> bij (f g) \<and> (\<forall>z. f g (main_site z)=main_site (g z))"
    using bchoice[OF h] by auto
  have r: "routed y" if y: "y\<in>f ` ?D" for y
  proof -
    obtain g where g: "g\<in>?D" "y=f g" using y by auto
    show ?thesis by (subst g(2), rule conjunct1[OF bspec[OF f g(1)]])
  qed
  have fr: "finite (f ` ?D)" by (rule finite_imageI, rule moves_finite)
  obtain L where a: "family L" "f ` ?D \<subseteq> word_group (hops L)"
    using routed_finite[OF fr r] by auto
  have neg: "\<not>extensively_amenable (hops L)"
  proof
    assume e: "extensively_amenable (hops L)"
    have w: "extensively_amenable (f ` ?D)" by (rule route_word_action[OF e a(2)])
    have b: "bij g" if g: "g\<in>?D" for g using g by (auto simp: moves_def lattice_bij)
    have bad: "extensively_amenable ?D"
    proof (rule restrict_action[OF main_injection _ _ w])
      fix g assume g: "g\<in>?D"
      show "bij g" by (rule b[OF g])
      show "\<exists>h\<in>f ` ?D. bij h \<and> (\<forall>x. h (main_site x)=main_site (g x))"
        by (rule bexI[OF _ imageI[OF g]], rule conjunct2[OF bspec[OF f g]])
    qed
    then show False using finite_lattice_moves by simp
  qed
  have lift: "\<exists>h\<in>word_group (hops L). \<forall>z. h (main_site z)=main_site (g z)" if g: "g\<in>?D" for g
    by (rule bexI[OF _ subsetD[OF a(2) imageI[OF g]]], rule conjunct2[OF conjunct2[OF bspec[OF f g]]])
  show thesis by (rule that[OF a(1) neg], rule ballI, rule lift, assumption)
qed

theorem matching_family_exists: "\<exists>L. family L \<and> \<not>extensively_amenable (hops L)"
  by (rule routed_model, intro exI conjI, assumption+)

end
