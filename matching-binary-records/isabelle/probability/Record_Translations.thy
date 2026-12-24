theory Record_Translations
  imports Borel_Cost
begin

section \<open>A single translation on the entire record space\<close>

definition translate_record :: "signal \<Rightarrow> signal \<Rightarrow> signal" where
  "translate_record p a i = (a i \<noteq> p i)"

lemma translate_twice [simp]: "translate_record p (translate_record p a) = a"
  by (rule ext, unfold translate_record_def, blast)

lemma translate_continuous: "continuous_on UNIV (translate_record p)"
proof (rule continuous_on_coordinatewise_then_product)
  fix i
  let ?g = "\<lambda>b. b \<noteq> p i"
  let ?f = "\<lambda>a::signal. a i"
  have f: "continuous_on UNIV ?f" by (rule continuous_on_product_coordinates)
  have g: "continuous_on UNIV ?g" by (simp add: continuous_on_open_vimage open_discrete)
  have "continuous_on UNIV (?g \<circ> ?f)" by (rule continuous_on_compose[OF f], rule continuous_on_subset[OF g]) simp
  then show "continuous_on UNIV (\<lambda>a. translate_record p a i)" by (simp add: comp_def translate_record_def)
qed

lemma translate_diff [simp]: "(a i \<noteq> translate_record p a i) = p i"
  unfolding translate_record_def by blast

lemma translate_cost: "distortion a (translate_record p a) = distortion b (translate_record p b)"
  by (simp only: distortion_def holds_def translate_diff)

definition bill_for :: "sensor \<Rightarrow> nat \<times> place set" where
  "bill_for s = (case s of Inr (Inr (Inr (n,L))) \<Rightarrow> (n,set L) | _ \<Rightarrow> (0,{}))"

context coded
begin

lemma stable_delta:
  "delta (raw u) (raw (flip_bits e u)) = delta (raw v) (raw (flip_bits e v))"
  by (rule ext, rule set_eqI) (auto simp: delta_def raw_def flip_bits_def)

lemma stable_pattern:
  "(sample x u i \<noteq> sample y (flip_bits e u) i) = (sample x v i \<noteq> sample y (flip_bits e v) i)"
proof -
  obtain s k where i: "i=(s,k)" by (cases i) simp
  have width: "\<And>u v. (placed W (raw u) k \<noteq> placed W (raw v) k) = placed W (delta (raw u) (raw v)) k"
    by (simp only: delta_def[abs_def] placed_xor)
  have quote: "\<And>u v n A. (B.quote_word (raw u) n A k \<noteq> B.quote_word (raw v) n A k) =
      price_word (2^n) (units n \<circ> decode n) A (delta (raw u) (raw v) n) k"
    by (simp only: B.quote_word_def delta_def price_xor)
  have d: "delta (raw u) (raw (flip_bits e u)) = delta (raw v) (raw (flip_bits e v))" by (rule stable_delta)
  show ?thesis
  proof (cases s rule: sensor_cases)
    case 1
    show ?thesis by (simp only: i 1 sample_def emit width d)
  next
    case (2 n L)
    show ?thesis by (simp only: i 2 sample_def emit B.node_delta[OF raw_legal raw_legal] d)
  next
    case (3 n C)
    show ?thesis by (simp only: i 3 sample_def emit B.cut_delta[OF raw_legal raw_legal] d)
  next
    case (4 n L)
    show ?thesis by (cases "set L \<subseteq> places F n") (simp_all only: i 4 sample_def emit if_P if_not_P if_False if_True quote d)
  qed
qed

definition pattern :: "vertex \<Rightarrow> vertex \<Rightarrow> (nat \<Rightarrow> place) \<Rightarrow> signal" where
  "pattern x y e i = (sample x (\<lambda>_. False) i \<noteq> sample y (flip_bits e (\<lambda>_. False)) i)"

lemma pattern_moves: "translate_record (pattern x y e) (sample x u) = sample y (flip_bits e u)"
proof (rule ext)
  fix i
  have d: "pattern x y e i = (sample x u i \<noteq> sample y (flip_bits e u) i)"
    unfolding pattern_def by (rule stable_pattern)
  show "translate_record (pattern x y e) (sample x u) i = sample y (flip_bits e u) i"
    unfolding translate_record_def d by blast
qed
lemma zero_list:
  assumes z: "B.record_bound x (raw u) y (raw v) (bill_for ` S) 0"
    and m: "s\<in>S"
  shows "weyl_le (\<lambda>k. sample x u (s,k) \<noteq> sample y v (s,k)) 0"
proof (cases s rule: sensor_cases)
  case 1
  show ?thesis using z unfolding 1 sample_def emit B.record_bound_def by blast
next
  case (2 n L)
  show ?thesis using z unfolding 2 sample_def emit B.record_bound_def by blast
next
  case (3 n C)
  show ?thesis using z unfolding 3 sample_def emit B.record_bound_def by blast
next
  case (4 n L)
  have mem: "(n,set L)\<in>bill_for ` S" using imageI[OF m, where f=bill_for] unfolding 4 by (simp add: bill_for_def)
  show ?thesis
  proof (cases "set L\<subseteq>places F n")
    case True
    have q: "\<forall>n J. (n,J)\<in>bill_for ` S \<longrightarrow> finite J \<longrightarrow> J\<subseteq>places F n \<longrightarrow>
       weyl_le (\<lambda>k. B.quote_word (raw u) n J k \<noteq> B.quote_word (raw v) n J k) 0"
      using z unfolding B.record_bound_def by blast
    show ?thesis by (simp only: 4 sample_def emit if_P[OF True] q[rule_format, OF mem finite_set True])
  next
    case False
    show ?thesis by (simp add: 4 False sample_def zero_word)
  qed
qed

theorem all_record_translation:
  assumes f: "finite S"
  obtains e where "\<And>a. distortion a (translate_record (pattern x y e) a) = d x y"
    "\<And>s. s\<in>S \<Longrightarrow> weyl_le (\<lambda>k. pattern x y e (s,k)) 0"
proof -
  obtain e where exact: "\<And>u. distortion (sample x u) (sample y (flip_bits e u)) = d x y"
    and test: "\<And>u. B.record_bound x (raw u) y (raw (flip_bits e u)) (bill_for ` S) 0"
    by (rule input_optimum[where x=x and y=y, OF finite_imageI[OF f]]) (rule that, assumption+)
  show thesis
  proof (rule that[of e])
    fix a
    show "distortion a (translate_record (pattern x y e) a) = d x y"
      by (subst translate_cost[where b="sample x (\<lambda>_. False)"], simp only: pattern_moves exact)
  next
    fix s assume "s\<in>S"
    then show "weyl_le (\<lambda>k. pattern x y e (s,k)) 0"
      unfolding pattern_def by (rule zero_list[OF test])
  qed
qed

end
end

