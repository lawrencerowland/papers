theory Tree_Flow
  imports Tree_Segments
begin

section \<open>Selecting a route using the prefixes\<close>

definition family :: "directions list \<Rightarrow> digit \<Rightarrow> link set" where
  "family z d = (\<Union>u\<in>active z. branch u d)"

lemma family_finite [simp]: "finite (family z d)" by (simp add: family_def)

lemma family_active: "e\<in>family z d \<Longrightarrow> source e \<in> active z"
  by (auto simp only: family_def UN_iff dest: branch_origin)

lemma family_enabled: "e\<in>family z d \<Longrightarrow> e\<in>E"
  unfolding family_def by (auto simp only: UN_iff intro: branch_enabled)

lemma family_card:
  "card (family z d) \<le> routes^length z * (degreeN + height (length z))"
proof -
  have "card (family z d) \<le> (\<Sum>u\<in>active z. card (branch u d))"
    unfolding family_def by (rule card_UN_le[OF active_finite])
  also have "\<dots> \<le> (\<Sum>u\<in>active z. degreeN + height (length z))"
  proof (rule sum_mono)
    fix u assume "u\<in>active z"
    then have a: "length u=length z" by (rule active_len)
    show "card (branch u d) \<le> degreeN + height (length z)" using branch_card[of u d] by (simp only: a)
  qed
  also have "\<dots> = routes^length z * (degreeN + height (length z))" by (simp add: active_card)
  finally show ?thesis .
qed

lemma family_sum:
  "(\<Sum>e\<in>family z d. model.diff e S) =
    (\<Sum>u\<in>active z. mark S (at_node u) - mark S (at_node (u@[d])))"
proof -
  have dis: "\<forall>u\<in>active z. \<forall>v\<in>active z. u\<noteq>v \<longrightarrow> branch u d \<inter> branch v d = {}"
    by (auto dest: branch_origin)
  have "(\<Sum>e\<in>family z d. model.diff e S) =
      (\<Sum>u\<in>active z. \<Sum>e\<in>branch u d. model.diff e S)"
    unfolding family_def by (rule sum.UNION_disjoint[OF active_finite _ dis]) simp
  then show ?thesis by (simp only: branch_sum)
qed

definition chosen :: "nat \<Rightarrow> colour \<Rightarrow> directions list \<Rightarrow> extra \<Rightarrow> link set" where
  "chosen n i z d = {e\<in>family (take n z) (z!n,d). tone e=i}"

lemma route_properties:
  assumes len: "length z = Suc n" and a: "e\<in>chosen n i z d"
  shows "e\<in>E" "tone e=i" "past e=take n (component i z)" "length (source e)=n"
proof -
  have fam: "e\<in>family (take n z) (z!n,d)" and i: "tone e=i" using a unfolding chosen_def by auto
  show "e\<in>E" by (rule family_enabled[OF fam])
  show "tone e=i" by (rule i)
  have act: "source e \<in> active (take n z)" by (rule family_active[OF fam])
  then show "past e=take n (component i z)" by (simp add: past_def i)
  show "length (source e)=n" using active_len[OF act] len by simp
qed

lemma chosen_bundle:
  assumes n: "128\<le>n" and len: "length z=Suc n"
  shows "model.valid_bundle n i z (chosen n i z d)"
proof -
  have "card (chosen n i z d) \<le> card (family (take n z) (z!n,d))"
    by (rule card_mono[OF family_finite]) (auto simp: chosen_def)
  also have "\<dots> \<le> routes^length (take n z) * (degreeN + height (length (take n z)))" by (rule family_card)
  finally have b: "card (chosen n i z d) \<le> routes^n * (degreeN + height n)" by (simp add: len)
  have f: "finite (chosen n i z d)" by (simp add: chosen_def)
  show ?thesis
    unfolding model.valid_bundle_def
    by (intro conjI ballI impI f b route_properties[OF len] serial_distinct[OF n], assumption+)
qed

lemma chosen_sum:
  "(\<Sum>i\<in>UNIV. \<Sum>e\<in>chosen n i z d. model.diff e S) =
     (\<Sum>u\<in>active (take n z). mark S (at_node u) - mark S (at_node (u@[(z!n,d)])))"
  unfolding chosen_def
  by (subst sum.group[OF family_finite finite subset_UNIV]) (rule family_sum)

end
