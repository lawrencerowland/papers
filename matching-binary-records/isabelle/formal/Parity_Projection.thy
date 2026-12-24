theory Parity_Projection
  imports Price_Bound
begin

section \<open>Changing several copies of the same bit\<close>

definition live :: "('a \<Rightarrow> 't) \<Rightarrow> 'a set \<Rightarrow> 't set" where
  "live f D = {t. odd (card {z\<in>D. f z = t})}"

definition switch :: "'t \<Rightarrow> 't set \<Rightarrow> 't set" where
  "switch t S = (if t \<in> S then S - {t} else insert t S)"

lemma live_mem: "t \<in> live f D \<longleftrightarrow> odd (card {z\<in>D. f z = t})"
  by (simp add: live_def)

lemma odd_card_nonempty: "odd (card A) \<Longrightarrow> A \<noteq> {}"
  by (rule notI) simp

lemma live_subset: "live f D \<subseteq> f ` D"
proof
  fix t
  assume "t \<in> live f D"
  then have "{z\<in>D. f z = t} \<noteq> {}" unfolding live_mem by (rule odd_card_nonempty)
  then show "t \<in> f ` D" by auto
qed

lemma finite_live [simp]: "finite D \<Longrightarrow> finite (live f D)"
  by (rule finite_subset[OF live_subset]) simp

lemma add_flag:
  assumes "finite D" "z \<notin> D"
  shows "odd (card {a\<in>insert z D. P a}) = (odd (card {a\<in>D. P a}) \<noteq> P z)"
proof -
  have "{a\<in>insert z D. P a} =
        (if P z then insert z {a\<in>D. P a} else {a\<in>D. P a})" by auto
  with assms show ?thesis by simp
qed

lemma switch_flag:
  assumes f: "finite D"
  shows "odd (card {a\<in>switch z D. P a}) = (odd (card {a\<in>D. P a}) \<noteq> P z)"
proof (cases "z \<in> D")
  case True
  have fin: "finite (D-{z})" using f by simp
  have eq: "insert z (D-{z}) = D" using True by auto
  have "odd (card {a\<in>insert z (D-{z}). P a}) = (odd (card {a\<in>D-{z}. P a}) \<noteq> P z)"
    by (rule add_flag[OF fin]) simp
  then show ?thesis unfolding eq switch_def using True by auto
next
  case False
  show ?thesis by (simp only: switch_def if_not_P[OF False] add_flag[OF f False])
qed

lemma live_insert:
  assumes "finite D" "z \<notin> D"
  shows "live f (insert z D) = switch (f z) (live f D)"
  by (rule set_eqI) (simp only: switch_def live_mem add_flag[OF assms], auto simp: live_mem)

lemma parity_project:
  assumes "finite D"
  shows "odd (card {i\<in>D. P (f i)}) = odd (card {t\<in>live f D. P t})"
  using assms
proof (induction D rule: finite_induct)
  case empty
  then show ?case by (simp add: live_def)
next
  case (insert z D)
  then show ?case
    by (simp only: live_insert[OF insert.hyps] switch_flag[OF finite_live[OF insert.hyps(1)]]
        add_flag[OF insert.hyps] insert.IH)
qed

lemma project_boundary:
  assumes f: "finite D" and ep: "ends_at D (a \<circ> g) (b \<circ> g) x y"
  shows "ends_at (live g D) a b x y"
proof (unfold ends_at_def, intro allI)
  fix U
  have eq: "odd (card (crosses D (a \<circ> g) (b \<circ> g) U)) =
            odd (card (crosses (live g D) a b U))"
    unfolding crosses_def comp_apply by (rule parity_project[where f=g, OF f])
  have side: "odd (card (crosses D (a \<circ> g) (b \<circ> g) U)) = ((x \<in> U) \<noteq> (y \<in> U))"
    using ep unfolding ends_at_def by (rule spec)
  show "odd (card (crosses (live g D) a b U)) = ((x \<in> U) \<noteq> (y \<in> U))"
    using eq side by simp
qed

lemma project_cover:
  assumes fin: "finite H"
      and node: "\<And>t. odd (card {i\<in>D. f i=t}) = odd (card {j\<in>H. p (g j) = t})"
  shows "live f D \<subseteq> p ` live g H"
proof
  fix t
  assume "t \<in> live f D"
  then have "odd (card {j\<in>H. p (g j) = t})" by (simp add: live_mem node)
  then have "odd (card {s\<in>live g H. p s = t})"
    unfolding parity_project[where f=g and P="\<lambda>s. p s = t", OF fin] .
  then have "{s\<in>live g H. p s = t} \<noteq> {}" by (rule odd_card_nonempty)
  then show "t \<in> p ` live g H" by auto
qed

theorem (in priced_tree) changes_bound:
  fixes D :: "nat \<Rightarrow> 'a set" and g :: "nat \<Rightarrow> 'a \<Rightarrow> 't"
  assumes mem: "\<And>n i. i \<in> D n \<Longrightarrow> g n i \<in> T n"
      and fin: "\<And>n. finite (D n)" and cap: "\<And>n. card (D n) \<le> B"
      and node: "\<And>n t. odd (card {i\<in>D n. g n i=t}) =
           odd (card {j\<in>D (Suc n). p n (g (Suc n) j)=t})"
      and endpoint: "\<And>n. ends_at (D n) (l n \<circ> g n) (r n \<circ> g n) (pr n x) (pr n y)"
      and nn: "\<And>n t. t \<in> T n \<Longrightarrow> 0 \<le> w n t"
      and pay: "\<And>n. (\<Sum>i\<in>D n. w n (g n i)) \<le> M"
  shows "d x y \<le> M"
proof (rule array_bound[where S="\<lambda>n. live (g n) (D n)" and B=B])
  fix n
  have sub: "live (g n) (D n) \<subseteq> g n ` D n" by (rule live_subset)
  have fi: "finite (g n ` D n)" using fin by simp
  have legal: "g n ` D n \<subseteq> T n" using mem by auto
  show "live (g n) (D n) \<subseteq> T n" by (rule subset_trans[OF sub legal])
  show "finite (live (g n) (D n))" by (simp add: fin)
  have "card (live (g n) (D n)) \<le> card (g n ` D n)" by (rule card_mono[OF fi sub])
  also have "\<dots> \<le> card (D n)" by (rule card_image_le[OF fin])
  also have "\<dots> \<le> B" by (rule cap)
  finally show "card (live (g n) (D n)) \<le> B" .
  show "live (g n) (D n) \<subseteq> p n ` live (g (Suc n)) (D (Suc n))"
    by (rule project_cover[OF fin]) (rule node)
  show "ends_at (live (g n) (D n)) (l n) (r n) (pr n x) (pr n y)"
    by (rule project_boundary[OF fin endpoint])
  have "sum (w n) (live (g n) (D n)) \<le> sum (w n) (g n ` D n)"
    by (rule sum_mono2[OF fi sub]) (rule nn, use legal in blast)
  also have "\<dots> \<le> sum (w n \<circ> g n) (D n)"
    by (rule sum_image_le[OF fin]) (rule nn, rule mem, assumption)
  also have "\<dots> \<le> M" unfolding comp_def by (rule pay)
  finally show "sum (w n) (live (g n) (D n)) \<le> M" .
qed

end

