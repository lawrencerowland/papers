theory Large_Fixed_Group
  imports Coset_Elimination Complex_Main
begin

section \<open>A large alternating subgroup fixing a nonzero vector\<close>

context perms_on
begin

lemma average_invariant:
  fixes V :: "nperm \<Rightarrow> 'a::ab_group_add" and A :: "nperm \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes sub: "S\<subseteq>X" and g: "g permutes X"
    and h: "h permutes S"
    and add: "additive (A h)"
    and eq: "\<And>p. p permutes X \<Longrightarrow> A h (V p)= V (p \<circ> h)"
  shows "A h (\<Sum>p | p permutes S. V (g \<circ> p)) = (\<Sum>p | p permutes S. V (g \<circ> p))"
proof -
  let ?Q = "{p. p permutes S}"
  have b: "bij_betw (\<lambda>p. p \<circ> h) ?Q ?Q"
    by (rule bij_betw_byWitness[where f'="\<lambda>p. p \<circ> inv h"])
       (auto simp: comp_assoc permutes_inv_o[OF h] permutes_compose h permutes_inv)
  have "A h (\<Sum>p\<in>?Q. V (g \<circ> p)) = (\<Sum>p\<in>?Q. V (g \<circ> (p \<circ> h)))"
  proof (unfold additive.sum[OF add], rule sum.cong[OF refl])
    fix p assume p: "p\<in>?Q"
    then have "p permutes X" using sub by (auto intro: permutes_subset)
    then show "A h (V (g \<circ> p)) = V (g \<circ> (p \<circ> h))"
      by (simp only: eq[OF permutes_compose[OF _ g]] comp_assoc)
  qed
  also have "\<dots> = (\<Sum>p\<in>?Q. V (g \<circ> p))"
    by (rule sum.reindex_bij_betw[OF b, where g="\<lambda>p. V (g \<circ> p)"])
  finally show ?thesis .
qed

lemma signs_constant:
  assumes g: "g permutes X" and sub: "S\<subseteq>X" and p: "p permutes S"
    and odd: "\<And>k. \<not>evenperm k \<Longrightarrow> f k=(0::real)"
  shows "sign_r p * f (g \<circ> p) = sign_r g * f (g \<circ> p)"
proof -
  have eq: "evenperm (g \<circ> p) \<longleftrightarrow> (evenperm g=evenperm p)"
    by (rule evenperm_comp[OF permutes_imp_permutation[OF fin g] permutes_imp_permutation[OF finite_subset[OF sub fin] p]])
  show ?thesis by (cases "evenperm g=evenperm p") (auto simp: sign_def eq odd)
qed

theorem fixed_on_many_letters:
  fixes A :: "nperm \<Rightarrow> 'a::ab_group_add \<Rightarrow> 'a"
    and L :: "'a \<Rightarrow> real"
  assumes add: "\<And>p. p permutes X \<Longrightarrow> evenperm p \<Longrightarrow> additive (A p)"
    and act: "\<And>p h. p permutes X \<Longrightarrow> evenperm p \<Longrightarrow> h permutes X \<Longrightarrow> evenperm h \<Longrightarrow>
              A h (A p v) = A (p \<circ> h) v"
    and ident: "A id v=v" and scalar: "additive L" and nz: "L v \<noteq> 0"
  shows "\<exists>S\<subseteq>X. t \<le> card S \<and> (\<exists>w. w \<noteq> 0 \<and> (\<forall>h. h permutes S \<longrightarrow> evenperm h \<longrightarrow> A h w=w))"
proof (rule ccontr)
  assume no: "\<not>(\<exists>S\<subseteq>X. t \<le> card S \<and> (\<exists>w. w \<noteq> 0 \<and> (\<forall>h. h permutes S \<longrightarrow> evenperm h \<longrightarrow> A h w=w)))"
  let ?V = "\<lambda>p. if evenperm p then A p v else 0"
  let ?F = "\<lambda>p. L (?V p)"
  have eq: "\<And>p h. p permutes X \<Longrightarrow> h permutes X \<Longrightarrow> evenperm h \<Longrightarrow> A h (?V p) = ?V (p \<circ> h)"
  proof -
    fix p h assume p: "p permutes X" and h: "h permutes X" and e: "evenperm h"
    have parity: "evenperm (p \<circ> h) = evenperm p"
      by (simp add: evenperm_comp[OF permutes_imp_permutation[OF fin p] permutes_imp_permutation[OF fin h]] e)
    show "A h (?V p) = ?V (p \<circ> h)" by (cases "evenperm p")
        (simp_all add: parity act[OF p _ h e] additive.zero[OF add[OF h e]])
  qed
  have zero: "\<And>g S. g permutes X \<Longrightarrow> S\<subseteq>X \<Longrightarrow> t\<le>card S \<Longrightarrow> (\<Sum>p | p permutes S. ?F (g \<circ> p))=0"
  proof -
    fix g S assume g: "g permutes X" and sub: "S\<subseteq>X" and big: "t\<le>card S"
    let ?w = "\<Sum>p | p permutes S. ?V (g \<circ> p)"
    have inv: "\<forall>h. h permutes S \<longrightarrow> evenperm h \<longrightarrow> A h ?w = ?w"
    proof (intro allI impI)
      fix h assume h: "h permutes S" and e: "evenperm h"
      have hx: "h permutes X" by (rule permutes_subset[OF h sub])
      show "A h ?w = ?w"
        by (rule average_invariant[where A=A and V="?V", OF sub g h add[OF hx e]]) (rule eq[OF _ hx e], assumption)
    qed
    have "?w=0" using no sub big inv by blast
    then show "(\<Sum>p | p permutes S. ?F (g \<circ> p))=0"
      by (simp only: additive.sum[OF scalar, symmetric] additive.zero[OF scalar])
  qed
  have pl: "plain_eq ?F" unfolding plain_eq_def by (intro ballI allI impI zero) auto
  have sg: "signed_eq ?F"
    unfolding signed_eq_def
  proof (intro ballI allI impI)
    fix g S assume g: "g\<in>P" and sub: "S\<subseteq>X" and big: "t\<le>card S"
    have pg: "g permutes X" using g by simp
    have odd: "\<And>k. \<not>evenperm k \<Longrightarrow> ?F k=0" by (simp add: additive.zero[OF scalar])
    have "(\<Sum>p | p permutes S. sign_r p * ?F (g \<circ> p)) = (\<Sum>p | p permutes S. sign_r g * ?F (g \<circ> p))"
      by (intro sum.cong[OF refl], rule signs_constant[OF pg sub _ odd]) simp
    also have "\<dots>=0" by (simp only: sum_distrib_left[symmetric] zero[OF pg sub big] mult_zero_right)
    finally show "(\<Sum>p | p permutes S. sign_r p * ?F (g \<circ> p))=0" .
  qed
  have "?F id=0" by (rule simultaneous_vanishing[OF pl sg permutes_id])
  then show False using ident nz by simp
qed

end

end
