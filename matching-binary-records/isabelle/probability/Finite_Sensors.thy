theory Finite_Sensors
  imports Continuous_Records
begin

section \<open>Each sensor looks at only finitely many of the random bits\<close>

definition inspected :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> place) set" where
  "inspected n k = Pair n ` {i. to_nat i < k}"

lemma inspected_finite [simp]: "finite (inspected n k)"
proof -
  have "finite {i::place. to_nat i<k}"
    using finite_prefix[OF inj_to_nat subset_UNIV, where U="UNIV :: place set" and k=k] by simp
  then show ?thesis by (simp add: inspected_def)
qed

context coded
begin

lemma agreement:
  assumes same: "\<And>j. j\<in>inspected n k \<Longrightarrow> u j = v j"
  shows "parity_at to_nat {i\<in>raw u n. P i} k = parity_at to_nat {i\<in>raw v n. P i} k"
proof -
  have eq: "{i\<in>{i\<in>raw u n. P i}. to_nat i < k} = {i\<in>{i\<in>raw v n. P i}. to_nat i < k}"
  proof (rule set_eqI)
    fix i
    have b: "to_nat i<k \<Longrightarrow> u (n,i) = v (n,i)" by (rule same) (auto simp: inspected_def)
    show "(i\<in>{i\<in>{i\<in>raw u n. P i}. to_nat i < k}) =
          (i\<in>{i\<in>{i\<in>raw v n. P i}. to_nat i < k})" by (auto simp: raw_def b)
  qed
  show ?thesis by (simp only: parity_at_def eq)
qed

lemma finite_sensor:
  fixes s :: sensor
  obtains A where "finite A" "\<And>u v x. (\<And>j. j\<in>A \<Longrightarrow> u j=v j) \<Longrightarrow> sample x u (s,k) = sample x v (s,k)"
proof (cases s rule: sensor_cases)
  case 1
  show thesis
  proof (rule that[of "set_option (W k)"], simp)
    fix u v :: seed and x
    assume eq: "\<And>j. j \<in> set_option (W k) \<Longrightarrow> u j=v j"
    show "sample x u (s,k) = sample x v (s,k)"
      unfolding 1 sample_def emit using eq by (cases "W k") (auto simp: placed_def raw_def)
  qed
next
  case (2 n L)
  show thesis
  proof (rule that[of "inspected n k \<union> inspected (Suc n) k"], simp)
    fix u v :: seed and x
    assume eq: "\<And>j. j \<in> inspected n k \<union> inspected (Suc n) k \<Longrightarrow> u j=v j"
    have a: "\<And>j. j \<in> inspected n k \<Longrightarrow> u j=v j" by (rule eq) simp
    have b: "\<And>j. j \<in> inspected (Suc n) k \<Longrightarrow> u j=v j" by (rule eq) simp
    show "sample x u (s,k) = sample x v (s,k)"
      unfolding 2 sample_def emit B.node_word_def by (simp only: agreement[OF a] agreement[OF b])
  qed
next
  case (3 n C)
  show thesis
  proof (rule that[of "inspected n k"], simp)
    fix u v :: seed and x
    assume eq: "\<And>j. j\<in>inspected n k \<Longrightarrow> u j=v j"
    show "sample x u (s,k) = sample x v (s,k)"
      unfolding 3 sample_def emit B.cut_word_def crosses_def by (simp only: agreement[OF eq])
  qed
next
  case (4 n L)
  let ?xs = "slots (2^n) (units n \<circ> decode n) (set L)"
  let ?cell = "?xs ! (k mod length ?xs)"
  show thesis
  proof (rule that[of "Pair n ` set_option ?cell"], simp)
    fix u v :: seed and x
    assume eq: "\<And>j. j\<in>Pair n ` set_option ?cell \<Longrightarrow> u j=v j"
    have f: "flagged (raw u n) ?cell = flagged (raw v n) ?cell"
      using eq by (cases "?cell") (auto simp: raw_def)
    show "sample x u (s,k) = sample x v (s,k)"
      by (simp only: 4 sample_def emit B.quote_word_def price_word_def cycle_word_def f)
  qed
qed
lemma sample_bit_continuous:
  "continuous_on UNIV (\<lambda>p. sample (fst p) (snd p) i)"
proof (unfold continuous_on_open_vimage[OF open_UNIV], intro allI impI)
  fix B :: "bool set"
  obtain n where nx: "\<And>x y u. front n x = front n y \<Longrightarrow> sample x u i = sample y u i"
    using sample_local[of i] by blast
  obtain s k where i: "i=(s,k)" by (cases i) simp
  obtain A where fin: "finite A" and au: "\<And>u v x. (\<And>j. j\<in>A \<Longrightarrow> u j=v j) \<Longrightarrow> sample x u (s,k)=sample x v (s,k)"
    by (rule finite_sensor[where s=s and k=k]) (rule that, assumption, blast)
  let ?P = "(\<lambda>p. sample (fst p) (snd p) i) -` B \<inter> UNIV"
  show "open ?P"
  proof (subst open_subopen, intro ballI)
    fix p assume p: "p\<in>?P"
    let ?T = "{y::vertex. \<forall>j\<in>{..<n}. y j \<in> {fst p j}}"
    let ?R = "{v::seed. \<forall>j\<in>A. v j \<in> {snd p j}}"
    have o: "open (?T \<times> ?R)"
      by (rule open_Times, rule product_topology_basis'[where x="\<lambda>i. i"], simp, rule open_discrete,
          rule product_topology_basis'[where x="\<lambda>i. i", OF fin], rule open_discrete)
    have sub: "?T \<times> ?R \<subseteq> ?P"
    proof
      fix q assume q: "q\<in>?T \<times> ?R"
      have a: "front n (fst p) = front n (fst q)" by (rule ext) (use q in \<open>auto simp: front_def\<close>)
      have b: "\<And>j. j\<in>A \<Longrightarrow> snd p j=snd q j" using q by auto
      have c: "sample (fst p) (snd p) i = sample (fst q) (snd p) i" by (rule nx[OF a])
      also have "\<dots>=sample (fst q) (snd q) i" unfolding i by (rule au[OF b])
      finally have eq: "sample (fst p) (snd p) i = sample (fst q) (snd q) i" .
      show "q\<in>?P" using p by (simp add: eq)
    qed
    have mem: "p\<in>?T \<times> ?R" by (cases p) auto
    show "\<exists>T. open T \<and> p\<in>T \<and> T \<subseteq> ?P" by (rule exI[of _ "?T \<times> ?R"], rule conjI[OF o conjI[OF mem sub]])
  qed
qed

theorem sample_continuous: "continuous_on UNIV (\<lambda>p. sample (fst p) (snd p))"
  by (rule continuous_on_coordinatewise_then_product) (rule sample_bit_continuous)

end
end

