theory Borel_Cost
  imports Finite_Sensors
begin

section \<open>The record cost is Borel on the full product\<close>

lemma record_coord:
  fixes a :: "'i::countable"
  shows "(\<lambda>x. x a) \<in> measurable (borel :: ('i \<Rightarrow> bool) measure) (count_space UNIV)"
proof -
  have c: "continuous_on UNIV (\<lambda>x::'i \<Rightarrow> bool. x a)" by (rule continuous_on_product_coordinates)
  show ?thesis by (subst measurable_cong_sets[OF refl sets_borel_eq_count_space, symmetric])
     (rule borel_measurable_continuous_onI[OF c])
qed

lemma record_readout:
  assumes a: "A \<in> borel_measurable M"
  shows "(\<lambda>u. A u (j::'i::countable)) \<in> measurable M (count_space (UNIV::bool set))"
  by (rule measurable_compose[OF a record_coord])

lemma ground_measurable:
  fixes A B :: "'b \<Rightarrow> signal"
  assumes a: "A \<in> borel_measurable M" and b: "B \<in> borel_measurable M"
  shows "(\<lambda>u. distortion (A u) (B u)) \<in> borel_measurable M"
proof (rule borel_measurableI_le)
  fix t :: real
  have one[measurable]: "(\<lambda>u. A u j) \<in> measurable M (count_space UNIV)" for j
    by (rule record_readout[OF a])
  have two[measurable]: "(\<lambda>u. B u j) \<in> measurable M (count_space UNIV)" for j
    by (rule record_readout[OF b])
  show "{u\<in>space M. distortion (A u) (B u) \<le> t} \<in> sets M"
    unfolding dist_le_iff holds_def countable_weyl hits_def by measurable
qed

definition charge :: "signal \<times> signal \<Rightarrow> real" where
  "charge z = distortion (fst z) (snd z)"

theorem charge_borel: "charge \<in> borel_measurable borel"
  unfolding charge_def[abs_def] by (rule ground_measurable, rule borel_measurable_continuous_onI, intro continuous_intros,
        rule borel_measurable_continuous_onI, intro continuous_intros)

end
