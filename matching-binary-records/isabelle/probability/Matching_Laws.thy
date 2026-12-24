theory Matching_Laws
  imports Dense_Classes Record_Translations Transport_Laws
begin

section \<open>An injective measurable assignment and an optimal reversible match\<close>

context coded
begin

theorem law_measurable: "law \<in> measurable borel (prob_algebra bits)"
proof -
  have c: "(\<lambda>x::vertex. (bits :: seed measure)) \<in> measurable bits (prob_algebra bits)"
    by (rule measurable_const) (simp add: space_prob_algebra bits_probability)
  have m: "law \<in> measurable bits (prob_algebra bits)"
    unfolding law_def[abs_def] by (rule measurable_distr_prob_space2[OF c joint_sample])
  show ?thesis using m by (simp only: measurable_cong_sets[OF sets_bits refl])
qed

theorem law_injective: "inj law"
proof (rule injI)
  fix x y assume eq: "law x = law y"
  interpret P: prob_space "law y" by (rule law_probability)
  have a: "AE s in law y. sample x (recover s) = s" by (subst eq[symmetric], rule law_carrier)
  have b: "AE s in law y. sample y (recover s) = s" by (rule law_carrier)
  have "AE s in law y. x=y"
    using a b by eventually_elim (metis separated_parameters)
  then show "x=y" by simp
qed

lemma translate_measurable:
  "translate_record p \<in> measurable bits bits"
  by (simp only: measurable_cong_sets[OF sets_bits sets_bits] borel_measurable_continuous_onI[OF translate_continuous])

lemma push_pattern:
  "distr (law x) bits (translate_record (pattern x y e)) = law y"
proof -
  have g: "translate_record (pattern x y e) \<circ> sample x = sample y \<circ> flip_bits e"
    by (rule ext, simp add: pattern_moves)
  show ?thesis unfolding law_def by (simp only: distr_distr[OF translate_measurable sample_measurable]
      g distr_distr[OF sample_measurable turn_map, symmetric] turn_preserves)
qed

theorem ideal_match:
  assumes f: "finite S"
  obtains p where "distr (law x) bits (translate_record p) = law y"
    "\<And>a. distortion a (translate_record p a) = d x y"
    "\<And>s. s\<in>S \<Longrightarrow> weyl_le (\<lambda>k. p (s,k)) 0"
proof -
  obtain e where c: "\<And>a. distortion a (translate_record (pattern x y e) a)=d x y"
    and z: "\<And>s. s\<in>S \<Longrightarrow> weyl_le (\<lambda>k. pattern x y e (s,k)) 0"
    by (rule all_record_translation[OF f, where x=x and y=y]) (rule that, assumption, blast)
  show thesis by (rule that[OF push_pattern c z])
qed
end

theorem analytic_matching:
  assumes d: "unit_pseudometric d" and a: "analytic_input d"
  obtains P where "P \<in> measurable borel (prob_algebra bits)" "inj P"
    "\<And>x. prob_space (P x)"
    "\<And>x y. transport (P x) (P y) = d x y"
    "\<And>x y S. finite S \<Longrightarrow> \<exists>p. distr (P x) bits (translate_record p) = P y \<and>
       (\<forall>u. distortion u (translate_record p u) = d x y) \<and>
       (\<forall>s\<in>S. weyl_le (\<lambda>k. p (s,k)) 0)"
proof -
  obtain A where t: "sublevel_trees d A" using simultaneous_trees[OF a] by blast
  obtain W where ok: "coded d (certificates A) W" using installed_code[OF d t] by blast
  interpret C: coded d "certificates A" W by (rule ok)
  show thesis
  proof (rule that[OF C.law_measurable C.law_injective C.law_probability C.law_isometry])
    fix x y and S :: "sensor set" assume f: "finite S"
    show "\<exists>p. distr (C.law x) bits (translate_record p) = C.law y \<and>
       (\<forall>u. distortion u (translate_record p u) = d x y) \<and>
       (\<forall>s\<in>S. weyl_le (\<lambda>k. p (s,k)) 0)"
      by (rule C.ideal_match[OF f, where x=x and y=y]) blast
  qed
qed

corollary two_transport_prices:
  obtains P where "inj P" "transport (P black) (P flash) = 0" "transport (P black) (P white) = 1/3"
proof -
  obtain P where i: "inj P" and t: "\<And>x y. transport (P x) (P y)=third x y"
    by (rule analytic_matching[OF third_unit third_analytic]) (rule that, assumption+)
  show thesis by (rule that[OF i]) (simp_all only: t third_near third_far)
qed
end
