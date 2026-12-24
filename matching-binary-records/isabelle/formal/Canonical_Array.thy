theory Canonical_Array
  imports Separated_Blocks
begin

section \<open>Positions in the binary arrays of a closed presentation\<close>

type_synonym place = "(bool \<times> bool \<times> nat \<times> nat) list \<times> nat"

definition places :: "ticket set \<Rightarrow> nat \<Rightarrow> place set" where
  "places F n = ((\<lambda>z. map z [0..<n]) ` F) \<times> UNIV"

definition decode :: "nat \<Rightarrow> place \<Rightarrow> ticket" where
  "decode n i k = (if k<n then fst i ! k else undefined)"

lemma decode_front:
  "decode n (map z [0..<n],j) = front n z"
  by (rule ext) (auto simp: decode_def front_def)

lemma places_legal:
  assumes a: "i \<in> places F n"
  shows "decode n i \<in> front n ` F"
proof -
  obtain z j where "z \<in> F" "i = (map z [0..<n],j)" using a unfolding places_def by auto
  then show ?thesis by (simp add: decode_front)
qed

lemma many_copies:
  assumes a: "t \<in> front n ` F" and f: "finite A"
  shows "\<exists>i\<in>places F n. i \<notin> A \<and> decode n i = t"
proof -
  obtain z where z: "z \<in> F" "t = front n z" using a by auto
  let ?j = "Suc (Max (snd ` A))"
  let ?i = "(map z [0..<n],?j)"
  have fresh: "?i \<notin> A"
  proof
    assume "?i \<in> A"
    then have mem: "?j \<in> snd ` A" by (rule image_eqI[of ?j snd ?i, rotated]) simp
    have "?j \<le> Max (snd ` A)" by (rule Max_ge[OF _ mem]) (simp add: f)
    then show False by simp
  qed
  have "?i \<in> places F n" using z by (auto simp: places_def)
  then show ?thesis by (rule bexI[of _ ?i, rotated]) (simp add: fresh decode_front z)
qed

abbreviation installed :: "(vertex \<Rightarrow> vertex \<Rightarrow> real) \<Rightarrow> ticket set \<Rightarrow>
    (nat \<Rightarrow> (nat \<times> place) option) \<Rightarrow> bool" where
  "installed d F W \<equiv>
     schedule d front (\<lambda>n. front n ` F) front
       (\<lambda>n t. front n (source t)) (\<lambda>n t. front n (target t)) rate
       (places F) decode (\<lambda>_. to_nat) W (\<lambda>n. 2^n) units"

theorem (in closed_prices) install:
  "\<exists>W. installed d F W"
proof -
  obtain W where cb: "contains_blocks (places F) W" and gg: "growing_gaps W"
    using separated_layout[of "places F"] by blast
  have "installed d F W"
  proof (rule schedule.intro[OF prefix.priced_tree_axioms], rule schedule_axioms.intro)
    show "\<And>n i. i \<in> places F n \<Longrightarrow> decode n i \<in> front n ` F" by (rule places_legal)
    show "\<And>n t A. t \<in> front n ` F \<Longrightarrow> finite A \<Longrightarrow> \<exists>i\<in>places F n. i \<notin> A \<and> decode n i=t"
      by (rule many_copies)
    show "\<And>n. 0 < (2^n :: nat)" by simp
    show "\<And>n t. rate n t = real (units n t) / real (2^n :: nat)" by (simp add: rate_def)
    show "contains_blocks (places F) W" by (rule cb)
    show "growing_gaps W" by (rule gg)
    show "\<And>n. inj_on to_nat (places F n)" by (rule inj_on_subset[OF inj_to_nat]) simp
  qed
  then show ?thesis by blast
qed

end
