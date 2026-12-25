theory Coset_Relations
  imports Word_Colours
begin

section \<open>The two coset equations and word indicators\<close>

locale perms_on =
  fixes X :: "nat set" and t :: nat
  assumes fin: "finite X" and threshold: "(t-1)*(t-1)<card X"
begin

abbreviation P where "P \<equiv> {g. g permutes X}"

definition signed_eq :: "(nperm \<Rightarrow> real) \<Rightarrow> bool" where
  "signed_eq F \<longleftrightarrow> (\<forall>g\<in>P. \<forall>S\<subseteq>X. t\<le>card S \<longrightarrow> (\<Sum>p | p permutes S. sign_r p * F (g \<circ> p))=0)"

definition plain_eq :: "(nperm \<Rightarrow> real) \<Rightarrow> bool" where
  "plain_eq F \<longleftrightarrow> (\<forall>g\<in>P. \<forall>S\<subseteq>X. t\<le>card S \<longrightarrow> (\<Sum>p | p permutes S. F (g \<circ> p))=0)"

definition sends :: "nperm \<Rightarrow> nperm \<Rightarrow> nperm \<Rightarrow> real" where
  "sends a b g = (if (\<forall>i. b (g i)=a i) then 1 else 0)"

lemma reorder:
  assumes eq: "\<forall>i. a (p i)=a i" and surj: "surj p"
  shows "sends a b (g \<circ> p) = sends a b g"
proof -
  have "((\<forall>i. b (g (p i))=a i) \<longleftrightarrow> (\<forall>i. b (g i)=a i))"
  proof
    assume lhs: "\<forall>i. b (g (p i))=a i"
    show "\<forall>i. b (g i)=a i"
    proof
      fix i
      obtain j where j: "p j=i" using surj by (metis surj_f_inv_f)
      have "b (g (p j))=a (p j)" using lhs eq by auto
      then show "b (g i)=a i" unfolding j .
    qed
  next
    assume "\<forall>i. b (g i)=a i"
    then show "\<forall>i. b (g (p i))=a i" using eq by auto
  qed
  then show ?thesis by (simp add: sends_def)
qed

lemma signed_sends:
  assumes few: "card (a ` X)<t"
  shows "signed_eq (sends a b)"
  unfolding signed_eq_def
proof (intro ballI allI impI)
  fix g S assume gs: "g\<in>P" and sub: "S\<subseteq>X" and big: "t\<le>card S"
  have small: "card (a ` X)<card S" using few big by simp
  obtain i j where i: "i\<in>S" and j: "j\<in>S" and ne: "i\<noteq>j" and swap: "exchange_at i j\<in>within_part X a"
    using same_fibre[OF fin sub small permutes_id] by auto
  let ?F = "\<lambda>p. sign_r p * sends a b (g \<circ> p)"
  have "(\<Sum>p | p permutes S. ?F p) = (\<Sum>p | p permutes S. ?F (p \<circ> exchange_at i j))"
    by (rule right_sum_swap[OF i j, symmetric])
  also have "\<dots> = (\<Sum>p | p permutes S. - (?F p))"
  proof (rule sum.cong[OF refl])
    fix p assume pm: "p\<in>{p. p permutes S}"
    have perm: "p permutes S" using pm by simp
    have eq: "\<forall>k. a (exchange_at i j k)=a k" using swap by (simp add: within_part_def)
    have onto: "surj (exchange_at i j)" by (rule permutes_surj[OF permutes_swap_id[OF i j]])
    show "?F (p \<circ> exchange_at i j) = - (?F p)"
      by (simp only: negative_swap(1)[OF perm finite_subset[OF sub fin] ne] comp_assoc[symmetric]
          reorder[OF eq onto] minus_mult_left)
  qed
  finally show "(\<Sum>p | p permutes S. ?F p)=0" by (simp add: sum_negf)
qed

lemma right_total:
  assumes pm: "p permutes X"
  shows "(\<Sum>g\<in>P. F (g \<circ> p))=sum (F::_\<Rightarrow>real) P"
proof -
  have c: "\<And>u v. u permutes X \<Longrightarrow> v\<in>P \<Longrightarrow> v \<circ> u\<in>P" by (simp add: permutes_compose)
  have b: "bij_betw (\<lambda>g. g \<circ> p) P P"
    by (rule bij_betw_byWitness[where f'="\<lambda>g. g \<circ> inv p"])
       (auto simp: c[OF pm] c[OF permutes_inv[OF pm]] comp_assoc permutes_inv_o[OF pm] permutes_compose pm permutes_inv)
  show ?thesis by (rule sum.reindex_bij_betw[OF b])
qed

lemma plain_sends:
  assumes few: "card (a ` X)<t" and van: "plain_eq f"
  shows "(\<Sum>g\<in>P. f g * sends a b g)=0"
proof -
  obtain S where sub: "S\<subseteq>X" and big: "t\<le>card S" and eq0: "\<forall>i\<in>S. \<forall>j\<in>S. a i=a j"
    using big_colour[OF fin few threshold] by blast
  have eq: "\<And>i j. i\<in>S \<Longrightarrow> j\<in>S \<Longrightarrow> a i=a j" using eq0 by blast
  let ?Q = "{p. p permutes S}"
  let ?A = "\<Sum>g\<in>P. f g * sends a b g"
  have fac: "\<And>p. p\<in>?Q \<Longrightarrow> (\<Sum>g\<in>P. f (g \<circ> p) * sends a b g)=?A"
  proof -
    fix p assume "p\<in>?Q"
    then have p: "p permutes S" by simp
    have kept: "\<forall>i. a (p i)=a i"
      proof
      fix i
      show "a (p i)=a i" by (cases "i\<in>S") (auto simp: permutes_not_in[OF p] intro: eq iffD2[OF permutes_in_image[OF p]])
    qed
    show "(\<Sum>g\<in>P. f (g \<circ> p) * sends a b g)=?A"
      using right_total[OF permutes_subset[OF p sub], of "\<lambda>g. f g * sends a b g"]
      by (simp only: reorder[OF kept permutes_surj[OF p]])
  qed
  have "(\<Sum>p\<in>?Q. ?A) = (\<Sum>p\<in>?Q. \<Sum>g\<in>P. f (g \<circ> p) * sends a b g)" by (intro sum.cong[OF refl] fac[symmetric])
  also have "\<dots> = (\<Sum>g\<in>P. (\<Sum>p\<in>?Q. f (g \<circ> p)) * sends a b g)" by (simp only: sum_distrib_right, rule sum.swap)
  also have "\<dots> = 0"
  proof (intro sum.neutral ballI)
    fix g assume g: "g\<in>P"
    have "(\<Sum>p\<in>?Q. f (g \<circ> p))=0" using van g sub big unfolding plain_eq_def by blast
    then show "(\<Sum>p\<in>?Q. f (g \<circ> p))*sends a b g=0" by simp
  qed
  finally have zero: "real (card ?Q) * ?A = 0" by simp
  have non: "0<card ?Q" by (simp only: card_gt_0_iff, intro conjI)
       (use permutes_id[of S] in blast, rule finite_permutations[OF finite_subset[OF sub fin]])
  then show ?thesis using zero by simp
qed

lemma minus_eq:
  assumes "signed_eq f" "signed_eq h"
  shows "signed_eq (\<lambda>g. f g - c * h g)"
  unfolding signed_eq_def
proof (intro ballI allI impI)
  fix g S assume g: "g\<in>P" and s: "S\<subseteq>X" "t\<le>card S"
  let ?Q = "{p. p permutes S}"
  have eq: "\<And>F. signed_eq F \<Longrightarrow> (\<Sum>p\<in>?Q. sign_r p * F (g \<circ> p))=0"
    using g s unfolding signed_eq_def by blast
  show "(\<Sum>p\<in>?Q. sign_r p * (f (g \<circ> p)-c*h (g \<circ> p)))=0"
    by (simp only: right_diff_distrib sum_subtractf mult.left_commute[of _ c]
                  sum_distrib_left[symmetric] eq[OF assms(1)] eq[OF assms(2)] mult_zero_right diff_zero)
qed

lemma top_avoids_climb:
  assumes sg: "signed_eq F" and g: "g\<in>P" and nz: "F g\<noteq>0"
    and top: "\<And>h. h\<in>P \<Longrightarrow> earlier g h \<Longrightarrow> F h=0"
    and sub: "S\<subseteq>X" and inc: "climbs g S"
  shows "card S<t"
proof (rule ccontr)
  let ?Q = "{p. p permutes S}"
  assume "\<not>card S<t"
  then have big: "t\<le>card S" by simp
  have "(\<Sum>p\<in>?Q. sign_r p * F (g \<circ> p)) = sign_r id * F (g \<circ> id)"
  proof (rule sum.mono_neutral_right[where S="{id}", THEN trans])
    show "finite ?Q" by (rule finite_permutations[OF finite_subset[OF sub fin]])
    show "{id}\<subseteq>?Q" by simp
    show "\<forall>p\<in>?Q - {id}. sign_r p * F (g \<circ> p) = 0"
    proof
      fix p assume p: "p\<in>?Q - {id}"
      then have m: "p permutes S" and ne: "p\<noteq>id" by simp_all
      have gp: "g \<circ> p\<in>P" using permutes_subset[OF m sub] g by (simp add: permutes_compose)
      show "sign_r p * F (g \<circ> p) = 0" by (simp only: top[OF gp climb_first[OF inc m ne]] mult_zero_right)
    qed
    show "(\<Sum>p\<in>{id}. sign_r p * F (g \<circ> p))=sign_r id * F (g \<circ> id)" by simp
  qed
  moreover have "(\<Sum>p\<in>?Q. sign_r p * F (g \<circ> p))=0" using g sub big sg unfolding signed_eq_def by blast
  ultimately show False using nz by simp
qed

lemma peak_indicator:
  assumes sg: "signed_eq F" and g: "g\<in>P" and nz: "F g\<noteq>0"
    and top: "\<And>h. h\<in>P \<Longrightarrow> earlier g h \<Longrightarrow> F h=0"
  obtains a b where "card (a ` X)<t" "sends a b g=1"
    "\<forall>h\<in>P. sends a b h\<noteq>0 \<longrightarrow> h=g \<or> earlier h g"
proof -
  have pg: "g permutes X" using g by simp
  obtain a :: nperm where few: "card (a ` X)<t" and dec: "\<forall>i\<in>X. \<forall>j\<in>X. i<j \<longrightarrow> a i=a j \<longrightarrow> g j<g i"
    by (rule fewer_colours[OF fin permutes_inj[OF pg] top_avoids_climb[OF sg g nz top]]) blast
  let ?b = "a \<circ> inv g"
  have atg: "sends a ?b g=1" by (simp add: sends_def permutes_inverses[OF pg])
  show thesis
  proof (rule that[OF few atg], intro ballI impI)
    fix h assume h: "h\<in>P" and hit: "sends a ?b h\<noteq>0"
    have ph: "h permutes X" using h by simp
    let ?p = "inv g \<circ> h"
    have perm: "?p permutes X" by (rule permutes_compose[OF ph permutes_inv[OF pg]])
    have id: "g \<circ> ?p=h" by (simp add: fun_eq_iff permutes_inverses[OF pg])
    show "h=g \<or> earlier h g"
    proof (cases "?p=id")
      case True then show ?thesis using id by simp
    next
      case False
      obtain i where i: "i\<in>X" "?p i\<in>X" "i < ?p i" "\<forall>j<i. ?p j=j"
        by (rule first_motion[OF perm False])
      have "a (?p i)=a i" using hit by (auto simp: sends_def split: if_splits)
      then have step: "g (?p i)<g i" using bspec[OF bspec[OF dec i(1)] i(2)] i(3) by simp
      have "earlier (g \<circ> ?p) g"
        unfolding earlier_def by (intro exI[of _ i]) (use step i(4) in auto)
      then show ?thesis using id by simp
    qed
  qed
qed

end

end
