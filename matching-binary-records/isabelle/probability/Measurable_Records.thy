theory Measurable_Records
  imports Fair_Bits Borel_Cost
begin

section \<open>The product law is carried by the record image\<close>

lemma sets_bits:
  "sets (bits :: ('i::countable \<Rightarrow> bool) measure) = sets borel"
proof -
  have "sets (bits :: ('i \<Rightarrow> bool) measure) = sets (PiM UNIV (\<lambda>_::'i. (borel::bool measure)))"
    by (rule sets_PiM_cong[OF refl]) (simp add: sets_borel_eq_count_space)
  then show ?thesis using sets_PiM_equal_borel by simp
qed

lemma sets_bits_pair:
  "sets (pair_measure (bits::('i::countable \<Rightarrow> bool) measure) (bits::('j::countable \<Rightarrow> bool) measure)) = sets borel"
  by (rule trans[OF sets_pair_measure_cong[OF sets_bits sets_bits]]) (rule arg_cong[where f=sets, OF borel_prod])

context coded
begin

lemma joint_sample: "(\<lambda>(x,u). sample x u) \<in> measurable (pair_measure bits bits) bits"
proof -
  have e: "(\<lambda>(x,u). sample x u) = (\<lambda>p. sample (fst p) (snd p))" by auto
  show ?thesis by (simp only: e measurable_cong_sets[OF sets_bits_pair sets_bits]
       borel_measurable_continuous_onI[OF sample_continuous])
qed

lemma sample_measurable [measurable]: "sample x \<in> measurable bits bits"
proof -
  have a: "(\<lambda>u. (x,u)) \<in> measurable bits (pair_measure bits bits)" by (rule measurable_Pair) simp_all
  show ?thesis using measurable_compose[OF a joint_sample] by simp
qed

lemma recover_measurable [measurable]: "recover \<in> measurable bits bits"
  by (rule bits_measurable, unfold recover_def, rule bits_component)

lemma on_carrier:
  "{s\<in>space bits. sample x (recover s) = s} \<in> sets bits"
proof -
  have h: "(\<lambda>s. sample x (recover s)) \<in> measurable bits bits"
    by (rule measurable_compose[OF recover_measurable sample_measurable])
  have h1[measurable]: "(\<lambda>s. sample x (recover s) i) \<in> measurable bits (count_space UNIV)" for i
    by (rule measurable_compose[OF h bits_component])
  show ?thesis unfolding fun_eq_iff by measurable
qed

end
end
