theory Young_Sums
  imports Square_Actions
begin

section \<open>Square Young symmetriser in the real regular representation\<close>

locale tableau =
  fixes X :: "'a set" and r :: "'a \<Rightarrow> 'b" and c :: "'a \<Rightarrow> 'd"
  assumes fin: "finite X"
    and separates: "\<And>x y. x\<in>X \<Longrightarrow> y\<in>X \<Longrightarrow> r x = r y \<Longrightarrow> c x = c y \<Longrightarrow> x=y"
begin

abbreviation rows where "rows \<equiv> within_part X r"
abbreviation cols where "cols \<equiv> within_part X c"

definition alternating_part :: "(('a \<Rightarrow> 'a) \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> real" where
  "alternating_part f g = (\<Sum>p\<in>cols. sign_r p * f (g \<circ> p))"

definition young :: "(('a \<Rightarrow> 'a) \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> real" where
  "young f g = (\<Sum>p\<in>rows. alternating_part f (g \<circ> p))"

lemma col_flip:
  assumes s: "exchange_at a b\<in>cols" and ne: "a \<noteq> b"
  shows "alternating_part f (g \<circ> exchange_at a b) = -alternating_part f g"
proof -
  have "(\<Sum>p\<in>cols. sign_r p * f ((g \<circ> exchange_at a b) \<circ> p)) =
        (\<Sum>p\<in>cols. sign_r (exchange_at a b \<circ> p) * f ((g \<circ> exchange_at a b) \<circ> (exchange_at a b \<circ> p)))"
    by (rule left_sum_swap[OF s, symmetric, where f="\<lambda>p. sign_r p * f ((g \<circ> exchange_at a b) \<circ> p)"])
  also have "\<dots> = (\<Sum>p\<in>cols. - (sign_r p * f (g \<circ> p)))"
  proof (rule sum.cong[OF refl])
    fix p assume p: "p\<in>cols"
    have perm: "p permutes X" using p by (simp add: within_part_def)
    have "(g \<circ> exchange_at a b) \<circ> (exchange_at a b \<circ> p) = g \<circ> p" by (simp add: fun_eq_iff)
    then show "sign_r (exchange_at a b \<circ> p) * f ((g \<circ> exchange_at a b) \<circ> (exchange_at a b \<circ> p)) =
         - (sign_r p * f (g \<circ> p))" by (simp add: negative_swap(2)[OF perm fin ne])
  qed
  finally show ?thesis by (simp add: alternating_part_def sum_negf)
qed

lemma row_flip:
  assumes s: "exchange_at a b\<in>rows"
  shows "young f (g \<circ> exchange_at a b) = young f g"
  unfolding young_def comp_assoc
  by (rule left_sum_swap[OF s, where f="\<lambda>p. alternating_part f (g \<circ> p)"])

lemma single_unsigned:
  assumes sub: "S\<subseteq>X" and big: "card (c ` X) < card S" and g: "g permutes X"
  shows "(\<Sum>p | p permutes S. alternating_part f (p \<circ> g)) = 0"
proof -
  obtain a b where a: "g a\<in>S" and b: "g b\<in>S" and ne: "a\<noteq>b" and s: "exchange_at a b\<in>cols"
    using same_fibre[OF fin sub big g] by blast
  let ?F = "\<lambda>p. alternating_part f (p \<circ> g)"
  have "(\<Sum>p | p permutes S. ?F p) = (\<Sum>p | p permutes S. ?F (p \<circ> exchange_at (g a) (g b)))"
    by (rule right_sum_swap[OF a b, symmetric])
  also have "\<dots> = (\<Sum>p | p permutes S. - (?F p))"
  proof (rule sum.cong[OF refl])
    fix p :: "'a \<Rightarrow> 'a"
    have "(p \<circ> exchange_at (g a) (g b)) \<circ> g = (p \<circ> g) \<circ> exchange_at a b"
      by (simp only: comp_assoc transport_swap[OF g])
    then show "?F (p \<circ> exchange_at (g a) (g b)) = - (?F p)" by (simp only: col_flip[OF s ne])
  qed
  finally show ?thesis by (simp add: sum_negf)
qed

lemma unsigned_zero:
  assumes sub: "S\<subseteq>X" and big: "card (c ` X) < card S" and g: "g permutes X"
  shows "(\<Sum>p | p permutes S. young f (p \<circ> g)) = 0"
proof -
  have "(\<Sum>p | p permutes S. young f (p \<circ> g)) =
        (\<Sum>q\<in>rows. \<Sum>p | p permutes S. alternating_part f (p \<circ> (g \<circ> q)))"
    unfolding young_def comp_assoc by (rule sum.swap)
  also have "\<dots> = 0"
  proof (rule sum.neutral, intro ballI)
    fix q assume q: "q\<in>rows"
    have "g \<circ> q permutes X" by (rule permutes_compose[OF _ g]) (use q in \<open>simp add: within_part_def\<close>)
    then show "(\<Sum>p | p permutes S. alternating_part f (p \<circ> (g \<circ> q))) = 0"
      by (rule single_unsigned[OF sub big])
  qed
  finally show ?thesis .
qed

lemma signed_zero:
  assumes sub: "S\<subseteq>X" and big: "card (r ` X) < card S" and g: "g permutes X"
  shows "(\<Sum>p | p permutes S. sign_r p * young f (p \<circ> g)) = 0"
proof -
  obtain a b where a: "g a\<in>S" and b: "g b\<in>S" and ne: "a\<noteq>b" and s: "exchange_at a b\<in>rows"
    using same_fibre[OF fin sub big g] by blast
  let ?F = "\<lambda>p. sign_r p * young f (p \<circ> g)"
  have "(\<Sum>p | p permutes S. ?F p) = (\<Sum>p | p permutes S. ?F (p \<circ> exchange_at (g a) (g b)))"
    by (rule right_sum_swap[OF a b, symmetric])
  also have "\<dots> = (\<Sum>p | p permutes S. - (?F p))"
  proof (rule sum.cong[OF refl])
    fix p assume perm: "p\<in>{p. p permutes S}"
    have d: "g a \<noteq> g b" using permutes_inj[OF g] ne by (auto simp: inj_def)
    have neg: "sign_r (p \<circ> exchange_at (g a) (g b)) = -sign_r p"
      by (rule negative_swap(1)[OF _ finite_subset[OF sub fin] d]) (use perm in simp)
    have "(p \<circ> exchange_at (g a) (g b)) \<circ> g = (p \<circ> g) \<circ> exchange_at a b"
      by (simp only: comp_assoc transport_swap[OF g])
    then show "?F (p \<circ> exchange_at (g a) (g b)) = - (?F p)" by (simp only: row_flip[OF s] neg minus_mult_left)
  qed
  finally show ?thesis by (simp add: sum_negf)
qed

theorem alternating_sum_zero:
  assumes sub: "S\<subseteq>X" and big: "card (r ` X) < card S" "card (c ` X) < card S" and g: "g permutes X"
  shows "(\<Sum>p | p permutes S \<and> evenperm p. young f (p \<circ> g)) = 0"
  by (rule even_half[OF _ _ finite_subset[OF sub fin]])
     (rule unsigned_zero[OF sub big(2) g], rule signed_zero[OF sub big(1) g])

lemma unique_identity:
  assumes a: "a\<in>rows" and b: "b\<in>cols" and eq: "a \<circ> b = id"
  shows "a=id \<and> b=id"
proof -
  have pa: "a permutes X" "\<And>x. r(a x) = r x" using a by (auto simp: within_part_def)
  have pb: "b permutes X" "\<And>x. c(b x) = c x" using b by (auto simp: within_part_def)
  have v: "\<And>x. a(b x)=x" using eq by (simp add: fun_eq_iff)
  have "b=id"
  proof (rule ext)
    fix x
    show "b x=id x"
    proof (cases "x\<in>X")
      case False then show ?thesis by (simp add: permutes_not_in[OF pb(1)])
    next
      case True
      have bx: "b x\<in>X" using True permutes_image[OF pb(1)] by blast
      have rb: "r(b x) = r x" using pa(2)[of "b x"] v by simp
      show ?thesis using separates[OF bx True rb pb(2)] by simp
    qed
  qed
  then show ?thesis using eq by simp
qed

theorem identity_coefficient:
  "young (\<lambda>p. if p=id then 1 else 0) id = 1"
proof -
  let ?f = "\<lambda>p. if p=id then 1 else (0::real)"
  have e: "\<And>p. p\<in>rows \<Longrightarrow> alternating_part ?f p = (if p=id then 1 else 0)"
  proof -
    fix p assume p: "p\<in>rows"
    have "alternating_part ?f p = (\<Sum>q\<in>cols. if q=id then (if p=id then 1 else 0) else 0)"
      unfolding alternating_part_def by (rule sum.cong[OF refl]) (auto split: if_splits dest: unique_identity[OF p])
    then show "alternating_part ?f p = (if p=id then 1 else 0)" by (simp add: part_finite[OF fin])
  qed
  have "young ?f id = (\<Sum>p\<in>rows. if p=id then 1 else 0)" unfolding young_def
    by (rule sum.cong[OF refl]) (simp add: e)
  then show ?thesis by (simp add: part_finite[OF fin])
qed

section \<open>A fixed linear combination in the image is zero\<close>

theorem fixed_sum_vanishes:
  fixes F :: "(('a \<Rightarrow> 'a) \<Rightarrow> real) \<Rightarrow> real"
    and d :: "('a \<Rightarrow> 'a) \<Rightarrow> real"
  assumes sub: "S\<subseteq>X" and big: "card (r ` X) < card S" "card (c ` X) < card S"
    and image: "\<And>f. F f = (\<Sum>g | g permutes X. d g * young f g)"
    and fixed: "\<And>p f. p permutes S \<Longrightarrow> evenperm p \<Longrightarrow> F (\<lambda>q. f (p \<circ> q)) = F f"
  shows "F f = 0"
proof -
  let ?A = "{p. p permutes S \<and> evenperm p}"
  have fa: "finite ?A" by (rule finite_subset[OF _ finite_permutations[OF finite_subset[OF sub fin]]]) auto
  have pos: "0 < card ?A" by (rule card_gt_0_iff[THEN iffD2]) (use fa in \<open>auto, metis evenperm_id permutes_id\<close>)
  have tr: "\<And>p g. young (\<lambda>q. f (p \<circ> q)) g = young f (p \<circ> g)"
    by (simp only: young_def alternating_part_def comp_assoc)
  have "real (card ?A) * F f = (\<Sum>p\<in>?A. F f)" by simp
  also have "\<dots> = (\<Sum>p\<in>?A. F (\<lambda>q. f (p \<circ> q)))" by (rule sum.cong[OF refl]) (auto simp: fixed)
  also have "\<dots> = (\<Sum>g | g permutes X. \<Sum>p\<in>?A. d g * young f (p \<circ> g))"
    unfolding image tr by (rule sum.swap)
  also have "\<dots> = 0"
  proof (rule sum.neutral, intro ballI)
    fix g assume g: "g\<in>{q. q permutes X}"
    have "(\<Sum>p\<in>?A. young f (p \<circ> g)) = 0" by (rule alternating_sum_zero[OF sub big]) (use g in simp)
    then show "(\<Sum>p\<in>?A. d g * young f (p \<circ> g)) = 0" by (simp only: sum_distrib_left[symmetric] mult_zero_right)
  qed
  finally show ?thesis using pos by auto
qed

end
end
