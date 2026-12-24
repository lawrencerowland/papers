theory Fair_Bits
  imports "HOL-Probability.Infinite_Product_Measure" "HOL-Probability.Probability_Mass_Function"
begin

section \<open>Symmetry of the infinite fair bit experiment\<close>

abbreviation coin :: "bool measure" where
  "coin \<equiv> measure_pmf (bernoulli_pmf (1/2))"

abbreviation bits :: "('i \<Rightarrow> bool) measure" where
  "bits \<equiv> PiM UNIV (\<lambda>_. coin)"

lemma coin_probability: "prob_space coin"
  by (rule measure_pmf.prob_space_axioms)

lemma bits_probability: "prob_space bits"
  by (rule prob_space_PiM, rule coin_probability)

lemma bits_space [simp]: "space bits = UNIV"
  by (auto simp: space_PiM PiE_iff)

lemma bits_component [measurable]:
  "(\<lambda>u. u i) \<in> measurable bits (count_space UNIV)"
  using measurable_component_singleton[where I=UNIV and M="\<lambda>_. coin" and i=i]
  by simp

lemma bits_measurable:
  fixes f :: "'b \<Rightarrow> 'i \<Rightarrow> bool"
  assumes m: "\<And>i. (\<lambda>x. f x i) \<in> measurable M (count_space UNIV)"
  shows "f \<in> measurable M bits"
proof (rule measurable_PiM_single)
  show "f \<in> space M \<rightarrow> PiE UNIV (\<lambda>_. space coin)" by (auto simp: PiE_iff)
  fix A and i::'i assume i: "i \<in> UNIV" and a: "A \<in> sets coin"
  have "(\<lambda>x. f x i) -` A \<inter> space M \<in> sets M" by (rule measurable_sets[OF m]) simp
  also have "(\<lambda>x. f x i) -` A \<inter> space M = {x\<in>space M. f x i \<in> A}" by blast
  finally show "{x\<in>space M. f x i \<in> A} \<in> sets M" .
qed

definition twist :: "('i \<Rightarrow> bool) \<Rightarrow> ('i \<Rightarrow> bool) \<Rightarrow> 'i \<Rightarrow> bool" where
  "twist e x i = (x i \<noteq> e i)"

lemma twist_measurable [measurable]: "twist e \<in> measurable bits bits"
  by (rule bits_measurable) (unfold twist_def, measurable)

lemma coin_symmetry: "emeasure coin ((\<lambda>b. b \<noteq> v) -` A) = emeasure coin A"
proof -
  let ?f = "\<lambda>b::bool. b \<noteq> v"
  have inv: "?f (?f b) = b" for b by auto
  have bij: "bij_betw ?f (?f -` A) A" by (rule bij_betwI[where g="?f"]) (auto simp: inv)
  have eq: "card (?f -` A) = card A" by (rule bij_betw_same_card[OF bij])
  show ?thesis using eq by (simp add: measure_pmf_bernoulli_half emeasure_uniform_count_measure)
qed

lemma fair_twist:
  fixes e :: "'i \<Rightarrow> bool"
  shows "distr bits bits (twist e) = bits"
proof -
  interpret P: product_prob_space "\<lambda>_. coin" "UNIV :: 'i set"
    by (rule product_prob_spaceI) (simp add: coin_probability)
  show ?thesis
  proof (rule P.PiM_eq)
    show "sets (distr bits bits (twist e)) = sets bits" by simp
    fix J :: "'i set" and F :: "'i \<Rightarrow> bool set" assume j: "finite J" "J \<subseteq> UNIV" and f: "\<And>i. i \<in> J \<Longrightarrow> F i \<in> sets coin"
    let ?A = "prod_emb UNIV (\<lambda>_. coin) J (PiE J F)"
    let ?V = "\<lambda>i. (\<lambda>b. b \<noteq> e i) -` F i"
    have meas: "?A \<in> sets bits" by (intro sets_PiM_I) (auto simp: j)
    have pre: "twist e -` ?A \<inter> space bits = prod_emb UNIV (\<lambda>_. coin) J (PiE J ?V)"
      by (auto simp: twist_def prod_emb_def space_PiM PiE_iff Pi_iff)
    have "emeasure (distr bits bits (twist e)) ?A =
        emeasure bits (prod_emb UNIV (\<lambda>_. coin) J (PiE J ?V))"
      by (simp only: emeasure_distr[OF twist_measurable meas] pre)
    also have "\<dots> = (\<Prod>i\<in>J. emeasure coin (?V i))"
      by (rule P.emeasure_PiM_emb[OF j(2) j(1)]) simp
    also have "\<dots> = (\<Prod>i\<in>J. emeasure coin (F i))" by (simp only: coin_symmetry)
    finally show "emeasure (distr bits bits (twist e)) ?A = (\<Prod>i\<in>J. emeasure coin (F i))" .
  qed
qed

end
