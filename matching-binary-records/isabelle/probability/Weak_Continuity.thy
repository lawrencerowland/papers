theory Weak_Continuity
  imports Matching_Laws
begin

section \<open>Bounded continuous tests and singleton mass\<close>

context coded
begin

theorem weak_test:
  fixes g :: "signal \<Rightarrow> real" and f :: "nat \<Rightarrow> vertex"
  assumes g: "continuous_on UNIV g" "\<And>s. norm (g s) \<le> B"
    and t: "(f \<longlongrightarrow> x) sequentially"
  shows "((\<lambda>n. lebesgue_integral (law (f n)) g) \<longlongrightarrow> lebesgue_integral (law x) g) sequentially"
proof -
  interpret S: prob_space "bits::seed measure" by (rule bits_probability)
  have gm: "g\<in>borel_measurable bits" by (subst measurable_cong_sets[OF sets_bits refl],
     rule borel_measurable_continuous_onI[OF g(1)])
  have m: "(\<lambda>u. g (sample y u))\<in>borel_measurable bits" for y
    by (rule measurable_compose[OF sample_measurable gm])
  have p: "((\<lambda>n. sample (f n) u) \<longlongrightarrow> sample x u) sequentially" for u
    by (rule continuous_on_tendsto_compose[OF sample_parameter_continuous t]) simp_all
  have l: "((\<lambda>n. g (sample (f n) u)) \<longlongrightarrow> g (sample x u)) sequentially" for u
    by (rule continuous_on_tendsto_compose[OF g(1) p]) simp_all
  show ?thesis
    unfolding law_def integral_distr[OF sample_measurable gm]
    by (rule integral_dominated_convergence[where w="\<lambda>_. B"])
       (rule m, rule m, rule S.integrable_const, rule AE_I2, rule l, rule AE_I2, rule g(2))
qed

lemma known_coordinate:
  assumes loc: "i \<in> places F n"
  shows "recover (sample x u) (n,i) = u (n,i)"
  using slot_recovers[OF loc] loc by (simp add: recover_def sample_def placed_def raw_def)

lemma singleton_bound: "Sigma_Algebra.measure (law x) {s} \<le> (1/2)^n"
proof -
  interpret S: prob_space "bits::seed measure" by (rule bits_probability)
  interpret P: product_prob_space "\<lambda>_. coin" "UNIV::(nat \<times> place) set"
    by (rule product_prob_spaceI) (rule coin_probability)
  obtain e where loc: "\<And>m. e m \<in> places F m"
    by (rule pointwise_matching[where x=x and y=x, OF finite.emptyI]) (rule that, assumption)
  let ?J = "(\<lambda>m. (m,e m)) ` {..<n}"
  let ?C = "\<lambda>j. {recover s j}"
  let ?B = "prod_emb UNIV (\<lambda>_. coin) ?J (PiE ?J ?C)"
  have card: "card ?J=n" by (subst card_image) (auto simp: inj_on_def)
  have sing: "{s}\<in>sets bits"
  proof -
    have eq: "{s}={v\<in>space bits. \<forall>i. v i=s i}" by (auto simp: fun_eq_iff)
    show ?thesis by (subst eq) measurable
  qed
  have box: "?B\<in>sets bits" by (intro sets_PiM_I) auto
  have sub: "sample x -` {s} \<inter> space bits \<subseteq> ?B"
  proof
    fix u assume a: "u\<in>sample x -` {s} \<inter> space bits"
    then have eq: "sample x u=s" by simp
    have c: "recover s (m,e m) = u (m,e m)" for m
      by (subst eq[symmetric], rule known_coordinate[OF loc])
    show "u\<in>?B" using c by (auto simp: prod_emb_def PiE_iff space_PiM)
  qed
  have coin_mass: "Sigma_Algebra.measure coin {b} = 1/2" for b
    by (simp add: measure_pmf_bernoulli_half measure_uniform_count_measure)
  have "Sigma_Algebra.measure (law x) {s} = S.prob (sample x -` {s} \<inter> space bits)"
    by (simp only: law_def measure_distr[OF sample_measurable sing])
  also have "\<dots> \<le> S.prob ?B" by (rule S.finite_measure_mono[OF sub box])
  also have "\<dots> = (\<Prod>j\<in>?J. Sigma_Algebra.measure coin (?C j))"
    by (rule P.measure_PiM_emb) auto
  also have "\<dots> = (1/2)^n" by (simp add: coin_mass card)
  finally show ?thesis .
qed

theorem singleton_zero: "Sigma_Algebra.measure (law x) {s} = 0"
proof (rule ccontr)
  let ?t = "Sigma_Algebra.measure (law x) {s}"
  assume "?t\<noteq>0"
  then have p: "0<?t" using measure_nonneg[of "law x" "{s}"] by linarith
  have h: "abs ((1/2)::real) < 1" by simp
  obtain n where "abs (((1/2)::real)^n) < ?t"
    using Archimedean_eventually_pow_inverse[OF h p] unfolding eventually_sequentially by blast
  then show False using singleton_bound[of x s n] by linarith
qed

end
section \<open>One family witnesses all of the assertions\<close>

theorem matching_binary_records:
  assumes d: "unit_pseudometric d" and a: "analytic_input d"
  obtains P where "P \<in> measurable borel (prob_algebra bits)" "inj P"
    "\<And>x. prob_space (P x)"
    "\<And>x s. Sigma_Algebra.measure (P x) {s} = 0"
    "\<And>(g::signal \<Rightarrow> real) B f x. continuous_on UNIV g \<Longrightarrow> (\<And>s. norm (g s)\<le>B) \<Longrightarrow>
       ((f::nat \<Rightarrow> vertex) \<longlongrightarrow> x) sequentially \<Longrightarrow>
       ((\<lambda>n. lebesgue_integral (P (f n)) g) \<longlongrightarrow> lebesgue_integral (P x) g) sequentially"
    "\<And>x y. transport (P x) (P y) = d x y"
    "\<And>x y S. finite S \<Longrightarrow> \<exists>p. distr (P x) bits (translate_record p) = P y \<and>
        (\<forall>u. distortion u (translate_record p u) = d x y) \<and>
        (\<forall>s\<in>S. weyl_le (\<lambda>k. p (s,k)) 0)"
proof -
  obtain A where t: "sublevel_trees d A" using simultaneous_trees[OF a] by blast
  obtain W where ok: "coded d (certificates A) W" using installed_code[OF d t] by blast
  interpret C: coded d "certificates A" W by (rule ok)
  show thesis
  proof (rule that[of C.law])
    show "C.law \<in> measurable borel (prob_algebra bits)" by (rule C.law_measurable)
    show "inj C.law" by (rule C.law_injective)
    show "\<And>x. prob_space (C.law x)" by (rule C.law_probability)
    show "\<And>x s. Sigma_Algebra.measure (C.law x) {s} = 0" by (rule C.singleton_zero)
    show "\<And>(g::signal \<Rightarrow> real) B f x. continuous_on UNIV g \<Longrightarrow> (\<And>s. norm (g s)\<le>B) \<Longrightarrow>
       ((f::nat \<Rightarrow> vertex) \<longlongrightarrow> x) sequentially \<Longrightarrow>
       ((\<lambda>n. lebesgue_integral (C.law (f n)) g) \<longlongrightarrow> lebesgue_integral (C.law x) g) sequentially"
      by (rule C.weak_test)
    show "\<And>x y. transport (C.law x) (C.law y)=d x y" by (rule C.law_isometry)
    fix x y and S :: "sensor set" assume f: "finite S"
    show "\<exists>p. distr (C.law x) bits (translate_record p) = C.law y \<and>
       (\<forall>u. distortion u (translate_record p u) = d x y) \<and>
       (\<forall>s\<in>S. weyl_le (\<lambda>k. p (s,k)) 0)"
      by (rule C.ideal_match[OF f, where x=x and y=y]) blast
  qed
qed

end

