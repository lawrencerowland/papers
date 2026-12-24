theory Continuous_Records
  imports Analytic_Input
begin

section \<open>Continuity of a finite reading and recovery of the parameter\<close>

instance bool :: second_countable_topology
proof
  show "\<exists>B::bool set set. countable B \<and> open = generate_topology B"
    by (rule exI[of _ "range lessThan \<union> range greaterThan"]) (simp add: open_bool_def)
qed

lemma by_prefix_continuous:
  fixes f :: "vertex \<Rightarrow> 'a::topological_space"
  assumes loc: "\<And>x y. front n x = front n y \<Longrightarrow> f x=f y"
  shows "continuous_on UNIV f"
proof (unfold continuous_on_open_vimage[OF open_UNIV], intro allI impI)
  fix B :: "'a set"
  show "open (f -` B \<inter> UNIV)"
  proof (subst open_subopen, intro ballI)
    fix x assume x: "x \<in> f -` B \<inter> UNIV"
    let ?T = "{y::vertex. \<forall>i\<in>{..<n}. y i \<in> {x i}}"
    have o: "open ?T" by (rule product_topology_basis'[where x="\<lambda>i. i"]) (simp_all add: open_discrete)
    have e: "front n x = front n y" if "y\<in>?T" for y
      by (rule ext) (use that in \<open>auto simp: front_def\<close>)
    have sub: "?T \<subseteq> f -` B \<inter> UNIV" proof
      fix y assume y: "y \<in> ?T"
      have "f x=f y" by (rule loc[OF e[OF y]])
      with x show "y \<in> f -` B \<inter> UNIV" by simp
    qed
    show "\<exists>T. open T \<and> x\<in>T \<and> T \<subseteq> f -` B \<inter> UNIV" by (rule exI[of _ ?T], intro conjI, rule o, simp, rule sub)
  qed
qed

context coded
begin

lemma sample_visible:
  "sample x u (cut_row n C,0) = (front n x \<in> cut_set n C)"
  by (simp add: sample_def emit B.cut_word_def parity_at_def)

theorem separated_parameters:
  assumes same: "sample x u = sample y v"
  shows "x=y"
proof (rule ext)
  fix i
  obtain L where l: "\<And>z. (front (Suc i) z \<in> cut_set (Suc i) L) = (front (Suc i) z \<in> {z. z i})"
    by (rule finite_labels[where n="Suc i" and C="{z. z i}"]) (rule that, assumption)
  have "sample x u (cut_row (Suc i) L,0)=sample y v (cut_row (Suc i) L,0)" by (simp only: same)
  then show "x i=y i" by (simp only: sample_visible l) (simp add: front_def)
qed

lemma sample_local:
  "\<exists>n. \<forall>x y u. front n x = front n y \<longrightarrow> sample x u i=sample y u i"
proof -
  obtain s k where i: "i=(s,k)" by (cases i) simp
  show ?thesis
  proof (cases s rule: sensor_cases)
    case 1
    then show ?thesis by (simp add: i sample_def emit)
  next
    case (2 n L)
    then show ?thesis by (simp add: i sample_def emit)
  next
    case (3 n C)
    show ?thesis by (rule exI[of _ n]) (simp add: i 3 sample_def emit B.cut_word_def)
  next
    case (4 n L)
    then show ?thesis by (simp add: i sample_def emit)
  qed
qed

theorem sample_parameter_continuous: "continuous_on UNIV (\<lambda>x. sample x u)"
proof (rule continuous_on_coordinatewise_then_product)
  fix i
  obtain n where c: "\<And>x y. front n x=front n y \<Longrightarrow> sample x u i=sample y u i" using sample_local by blast
  show "continuous_on UNIV (\<lambda>x. sample x u i)" by (rule by_prefix_continuous[OF c])
qed

end
end
