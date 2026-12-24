theory Countable_Records
  imports Analytic_Weyl
begin

section \<open>One countable set of rows for every problem\<close>

type_synonym letters = "(bool \<times> bool \<times> nat \<times> nat) list"
type_synonym sensor = "unit + ((nat \<times> letters) + ((nat \<times> bool list list) + (nat \<times> place list)))"

abbreviation width_row :: sensor where "width_row \<equiv> Inl ()"
abbreviation node_row :: "nat \<Rightarrow> letters \<Rightarrow> sensor" where "node_row n L \<equiv> Inr (Inl (n,L))"
abbreviation cut_row :: "nat \<Rightarrow> bool list list \<Rightarrow> sensor" where "cut_row n L \<equiv> Inr (Inr (Inl (n,L)))"
abbreviation price_row :: "nat \<Rightarrow> place list \<Rightarrow> sensor" where "price_row n L \<equiv> Inr (Inr (Inr (n,L)))"

type_synonym signal = "sensor \<times> nat \<Rightarrow> bool"

definition holds :: "signal \<Rightarrow> signal \<Rightarrow> real \<Rightarrow> bool" where
  "holds u v M \<longleftrightarrow> (\<forall>s. weyl_le (\<lambda>k. u (s,k) \<noteq> v (s,k)) M)"

definition cut_set :: "nat \<Rightarrow> bool list list \<Rightarrow> vertex set" where
  "cut_set n L = {x. map x [0..<n] \<in> set L}"

lemma finite_labels:
  fixes C :: "vertex set"
  obtains L where "\<And>x. (front n x \<in> cut_set n L) = (front n x \<in> C)"
proof -
  let ?S = "{v::bool list. set v \<subseteq> UNIV \<and> length v=n}"
  let ?T = "(\<lambda>x. map x [0..<n]) ` (C \<inter> range (front n))"
  have f: "finite ?S" by (rule finite_lists_length_eq) simp
  have ft: "finite ?T" by (rule finite_subset[OF _ f]) auto
  obtain L where L: "set L = ?T" using finite_list[OF ft] by (elim exE) assumption
  have inj: "front n x = front n y" if eq: "map (front n x) [0..<n] = map (front n y) [0..<n]"
    for x y
  proof (rule ext)
    fix i
    have "\<And>i. i < n \<Longrightarrow> front n x i = front n y i"
      using eq unfolding map_eq_conv by auto
    then show "front n x i = front n y i" by (cases "i<n") (simp_all add: front_def)
  qed
  show thesis
  proof (rule that[of L])
    fix x
    show "(front n x \<in> cut_set n L) = (front n x \<in> C)"
    proof
      assume "front n x \<in> cut_set n L"
      then obtain y where h: "map (front n x) [0..<n] = map (front n y) [0..<n]"
        "front n y \<in> C" unfolding cut_set_def L by (auto intro: that)
      show "front n x \<in> C" using inj[OF h(1)] h(2) by simp
    next
      assume x: "front n x \<in> C"
      show "front n x \<in> cut_set n L" unfolding cut_set_def L using x by auto
    qed
  qed
qed

locale coded =
  fixes d :: "vertex \<Rightarrow> vertex \<Rightarrow> real" and F :: "ticket set"
       and W :: "nat \<Rightarrow> (nat \<times> place) option"
  assumes valid: "installed d F W"
      and rep: "represents d F W"
begin

sublocale B: schedule d front "\<lambda>n. front n ` F" front
       "\<lambda>n t. front n (source t)" "\<lambda>n t. front n (target t)" rate
       "places F" decode "\<lambda>_. to_nat" W "\<lambda>n. 2^n" units
  by (rule valid)

definition encode :: "vertex \<Rightarrow> (nat \<Rightarrow> place set) \<Rightarrow> signal" where
  "encode x U sk =
   (case sk of (s,k) \<Rightarrow>
      (case s of
         Inl _ \<Rightarrow> placed W U k
       | Inr (Inl (n,L)) \<Rightarrow> B.node_word U n (decode n (L,0)) k
       | Inr (Inr (Inl (n,L))) \<Rightarrow> B.cut_word x U n (cut_set n L) k
       | Inr (Inr (Inr (n,L))) \<Rightarrow> (if set L \<subseteq> places F n then B.quote_word U n (set L) k else False)))"

lemma off_tree:
  assumes law: "B.legal U" and off: "t \<notin> front n ` F"
  shows "\<not> B.node_word U n t k"
proof -
  have legal: "\<And>i m. i \<in> U m \<Longrightarrow> decode m i \<in> front m ` F"
    using law unfolding B.legal_def by (meson places_legal subsetD)
  have par: "front n (decode (Suc n) i) \<in> front n ` F" if iu: "i \<in> U (Suc n)" for i
  proof -
    obtain z where eq: "decode (Suc n) i = front (Suc n) z" "z\<in>F"
      using legal[OF iu] by auto
    show ?thesis by (simp add: eq)
  qed
  have one: "{i\<in>U n. decode n i = t} = {}" using off legal by auto
  have two: "{j\<in>U (Suc n). front n (decode (Suc n) j) = t} = {}" using off par by auto
  show ?thesis unfolding B.node_word_def one two by (simp add: parity_at_def)
qed

end
end
