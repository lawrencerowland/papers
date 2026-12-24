theory Transport_Laws
  imports Measurable_Records
begin

section \<open>Kantorovich transport for all couplings on the fixed product space\<close>

abbreviation pairs :: "(signal \<times> signal) measure" where
  "pairs \<equiv> pair_measure bits bits"

definition coupling :: "signal measure \<Rightarrow> signal measure \<Rightarrow> (signal \<times> signal) measure \<Rightarrow> bool" where
  "coupling P Q J \<longleftrightarrow> prob_space J \<and> sets J = sets pairs \<and>
       distr J bits fst = P \<and> distr J bits snd = Q"

definition transport :: "signal measure \<Rightarrow> signal measure \<Rightarrow> real" where
  "transport P Q = Inf {lebesgue_integral J charge | J. coupling P Q J}"

lemma charge_measurable: "charge \<in> borel_measurable pairs"
  by (subst measurable_cong_sets[OF sets_bits_pair refl], rule charge_borel)

lemma turn_map [measurable]: "flip_bits e \<in> measurable bits bits"
proof -
  have "flip_bits e = twist (\<lambda>j. snd j = e (fst j))"
    by (intro ext, simp add: twist_def flip_bits_def)
  then show ?thesis by (simp add: twist_measurable)
qed

lemma turn_preserves: "distr bits bits (flip_bits e) = bits"
proof -
  have "flip_bits e = twist (\<lambda>j. snd j = e (fst j))"
    by (intro ext, simp add: twist_def flip_bits_def)
  then show ?thesis by (simp add: fair_twist)
qed

context coded
begin

definition law :: "vertex \<Rightarrow> signal measure" where
  "law x = distr bits bits (sample x)"

lemma law_probability: "prob_space (law x)"
  unfolding law_def by (rule prob_space.prob_space_distr[OF bits_probability sample_measurable])

lemma law_carrier: "AE s in law x. sample x (recover s) = s"
  unfolding law_def by (subst AE_distr_iff[OF sample_measurable on_carrier]) (simp add: carrier)

lemma arbitrary_coupling:
  assumes joint: "coupling (law x) (law y) J"
  shows "d x y \<le> lebesgue_integral J charge"
proof -
  interpret J: prob_space J using joint by (simp add: coupling_def)
  have sets: "sets J = sets pairs" and a: "distr J bits fst = law x" and b: "distr J bits snd = law y"
    using joint unfolding coupling_def by blast+
  have f: "fst \<in> measurable J bits" and g: "snd \<in> measurable J bits"
    by (simp_all cong: measurable_cong_sets add: sets)
  have u: "AE z in J. sample x (recover (fst z)) = fst z"
    by (rule AE_distrD[OF f]) (simp only: a law_carrier)
  have v: "AE z in J. sample y (recover (snd z)) = snd z"
    by (rule AE_distrD[OF g]) (simp only: b law_carrier)
  have meas: "charge \<in> borel_measurable J"
    by (subst measurable_cong_sets[OF sets refl], rule charge_measurable)
  have bounded: "norm (charge z) \<le> 1" for z
    unfolding charge_def by (simp add: dist_unit)
  show ?thesis
  proof (rule J.integral_ge_const)
    show "integrable J charge"
      by (rule J.integrable_const_bound[where B=1, OF _ meas]) (rule AE_I2, rule bounded)
    show "AE z in J. d x y \<le> charge z"
      using u v
    proof eventually_elim
      case (elim z)
      show ?case using input_lower[of x y "recover (fst z)" "recover (snd z)"]
        by (simp only: elim charge_def)
    qed
  qed
qed

definition plan :: "vertex \<Rightarrow> vertex \<Rightarrow> (nat \<Rightarrow> place) \<Rightarrow> seed \<Rightarrow> signal \<times> signal" where
  "plan x y e u = (sample x u, sample y (flip_bits e u))"

lemma plan_measurable [measurable]: "plan x y e \<in> measurable bits pairs"
  unfolding plan_def[abs_def] by measurable

lemma plan_coupling: "coupling (law x) (law y) (distr bits pairs (plan x y e))"
proof -
  have fst: "fst \<circ> (plan x y e) = sample x" by (rule ext, simp add: plan_def)
  have snd: "snd \<circ> (plan x y e) = sample y \<circ> flip_bits e" by (rule ext, simp add: plan_def)
  have one: "distr (distr bits pairs (plan x y e)) bits fst = law x"
    by (simp only: distr_distr[OF measurable_fst plan_measurable] fst law_def)
  have two: "distr (distr bits pairs (plan x y e)) bits snd = law y"
    by (simp only: distr_distr[OF measurable_snd plan_measurable] snd
       distr_distr[OF sample_measurable turn_map, symmetric] turn_preserves law_def)
  have prob: "prob_space (distr bits pairs (plan x y e))"
    by (rule prob_space.prob_space_distr[OF bits_probability plan_measurable])
  show ?thesis by (simp add: coupling_def prob one two)
qed

theorem optimal_coupling:
  fixes A :: "(nat \<times> place set) set"
  assumes f: "finite A"
  obtains e where "coupling (law x) (law y) (distr bits pairs (plan x y e))"
      "lebesgue_integral (distr bits pairs (plan x y e)) charge = d x y"
      "\<And>u. charge (plan x y e u) = d x y"
      "\<And>u. B.record_bound x (raw u) y (raw (flip_bits e u)) A 0"
proof -
  interpret S: prob_space "bits :: seed measure" by (rule bits_probability)
  obtain e where exact: "\<And>u. distortion (sample x u) (sample y (flip_bits e u)) = d x y"
    and check: "\<And>u. B.record_bound x (raw u) y (raw (flip_bits e u)) A 0"
    by (rule input_optimum[where x=x and y=y, OF f]) (rule that, assumption+)
  have cost: "charge (plan x y e u) = d x y" for u by (simp add: charge_def plan_def exact)
  have full: "S.prob UNIV=1" using S.prob_space by simp
  have paid: "lebesgue_integral (distr bits pairs (plan x y e)) charge = d x y"
    by (simp add: integral_distr[OF plan_measurable charge_measurable] cost full)
  show ?thesis by (rule that[OF plan_coupling paid cost check])
qed

theorem law_isometry: "transport (law x) (law y) = d x y"
proof -
  let ?C = "{lebesgue_integral J charge | J. coupling (law x) (law y) J}"
  obtain e where plan: "coupling (law x) (law y) (distr bits pairs (plan x y e))"
      "lebesgue_integral (distr bits pairs (plan x y e)) charge = d x y"
    by (rule optimal_coupling[where x=x and y=y, OF finite.emptyI]) (rule that, assumption+)
  have mem: "d x y \<in> ?C"
    by (simp only: mem_Collect_eq, rule exI[of _ "distr bits pairs (plan x y e)"]) (simp add: plan)
  have low: "\<And>v. v \<in> ?C \<Longrightarrow> d x y \<le> v" using arbitrary_coupling by auto
  show ?thesis unfolding transport_def
    by (rule cInf_eq_minimum[OF mem low])
qed

end
end
