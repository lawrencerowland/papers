theory Square_Actions
  imports "HOL-Combinatorics.Permutations" "HOL.Real"
begin

section \<open>Involutions and permutations inside the fibres of a map\<close>

abbreviation exchange_at :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "exchange_at a b \<equiv> Transposition.transpose a b"

lemma sum_after_involution:
  fixes f :: "'a \<Rightarrow> real"
  assumes inA: "\<And>x. x\<in>A \<Longrightarrow> h x\<in>A" and undo: "\<And>x. x\<in>A \<Longrightarrow> h (h x) = x"
  shows "(\<Sum>x\<in>A. f (h x)) = sum f A"
proof -
  have bij: "bij_betw h A A" by (rule bij_betw_byWitness[where f'=h]) (auto simp: inA undo)
  show ?thesis by (rule sum.reindex_bij_betw[OF bij])
qed

definition within_part :: "'a set \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'a) set" where
  "within_part X r = {p. p permutes X \<and> (\<forall>x. r (p x) = r x)}"

lemma part_id [simp]: "id\<in>within_part X r"
  by (simp add: within_part_def)

lemma part_finite: "finite X \<Longrightarrow> finite (within_part X r)"
  unfolding within_part_def by (rule finite_subset[OF _ finite_permutations]) auto

lemma part_comp:
  assumes "a\<in>within_part X r" "b\<in>within_part X r"
  shows "a \<circ> b\<in>within_part X r"
  using assms by (auto simp: within_part_def permutes_compose)

lemma part_swap:
  assumes "a\<in>X" "b\<in>X" "r a = r b"
  shows "exchange_at a b \<in> within_part X r"
  using assms by (auto simp: within_part_def permutes_swap_id Transposition.transpose_def)

lemma left_sum_swap:
  assumes t: "exchange_at a b \<in> within_part X r"
  shows "(\<Sum>p\<in>within_part X r. f (exchange_at a b \<circ> p)) = sum (f::_\<Rightarrow>real) (within_part X r)"
  by (rule sum_after_involution) (rule part_comp[OF t], assumption, simp add: fun_eq_iff)

lemma right_sum_swap:
  assumes a: "a\<in>S" and b: "b\<in>S"
  shows "(\<Sum>p | p permutes S. f (p \<circ> exchange_at a b)) = sum (f::_\<Rightarrow>real) {p. p permutes S}"
  by (rule sum_after_involution)
     (simp only: mem_Collect_eq, rule permutes_compose[OF permutes_swap_id[OF a b]], assumption, simp add: fun_eq_iff)

lemma transport_swap:
  assumes "g permutes X"
  shows "exchange_at (g a) (g b) \<circ> g = g \<circ> exchange_at a b"
  by (simp add: transpose_comp_eq[OF permutes_bij[OF assms]] inv_f_f[OF permutes_inj[OF assms]])

lemma same_fibre:
  assumes fin: "finite X" and ins: "S\<subseteq>X" and size: "card (r ` X) < card S" and g: "g permutes X"
  obtains a b where "g a\<in>S" "g b\<in>S" "a\<noteq>b" "exchange_at a b \<in> within_part X r"
proof -
  let ?Y = "inv g ` S"
  have inv: "inv g permutes X" by (rule permutes_inv[OF g])
  have sub: "?Y \<subseteq> X" using image_mono[OF ins, of "inv g"] permutes_image[OF inv] by simp
  have card: "card ?Y = card S" by (rule card_image, rule inj_on_subset[OF permutes_inj[OF inv]]) simp
  have "card (r ` ?Y) \<le> card (r ` X)" by (rule card_mono[OF _ image_mono[OF sub]]) (simp add: fin)
  then have "\<not> inj_on r ?Y" using card size card_image[of r ?Y] by fastforce
  then obtain a b where a: "a\<in>?Y" and b: "b\<in>?Y" and dis: "a\<noteq>b" and eq: "r a=r b"
    unfolding inj_on_def by blast
  have fx: "\<And>x. x\<in>?Y \<Longrightarrow> g x\<in>S" by (auto simp: surj_f_inv_f[OF permutes_surj[OF g]])
  show thesis by (rule that[OF fx[OF a] fx[OF b] dis part_swap]) (use a b sub eq in blast)+
qed

abbreviation sign_r :: "('a \<Rightarrow> 'a) \<Rightarrow> real" where
  "sign_r p \<equiv> of_int (sign p)"

lemma negative_swap:
  assumes p: "p permutes S" and fin: "finite S" and ne: "a\<noteq>b"
  shows "sign_r (p \<circ> exchange_at a b) = -sign_r p"
    and "sign_r (exchange_at a b \<circ> p) = -sign_r p"
proof -
  have t: "permutation (exchange_at a b)" by (rule permutes_imp_permutation[where S="{a,b}"]) (auto intro: permutes_swap_id)
  have g: "permutation p" by (rule permutes_imp_permutation[OF fin p])
  show "sign_r (p \<circ> exchange_at a b) = -sign_r p" by (simp add: sign_compose[OF g t] sign_swap_id ne)
  show "sign_r (exchange_at a b \<circ> p) = -sign_r p" by (simp add: sign_compose[OF t g] sign_swap_id ne)
qed

lemma even_half:
  fixes f :: "('a \<Rightarrow> 'a) \<Rightarrow> real"
  assumes u: "(\<Sum>p | p permutes S. f p) = 0" and s: "(\<Sum>p | p permutes S. sign_r p * f p) = 0"
    and fin: "finite S"
  shows "(\<Sum>p | p permutes S \<and> evenperm p. f p) = 0"
proof -
  have eq: "{p. p permutes S \<and> evenperm p} = {p\<in>{q. q permutes S}. evenperm p}" by simp
  have "2 * (\<Sum>p | p permutes S \<and> evenperm p. f p) =
       (\<Sum>p | p permutes S. f p + sign_r p * f p)"
    unfolding eq sum.inter_filter[OF finite_permutations[OF fin]] sum_distrib_left
    by (rule sum.cong[OF refl]) (simp add: sign_def split: if_splits)
  then show ?thesis using s u by (simp add: sum.distrib)
qed

end
