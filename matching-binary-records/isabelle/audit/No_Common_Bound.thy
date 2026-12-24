theory No_Common_Bound
  imports Escaping_Chain
begin

section \<open>The missing premise really is necessary\<close>

lemma endpoint_theory:
  "priced_tree end_cost view (\<lambda>n. {..2*n}) truncate truncate (\<lambda>n i. truncate n (Suc i)) (\<lambda>_ _. 0)"
proof
  show "\<And>u v. 0 \<le> end_cost u v" by (simp add: end_cost_def)
  show "\<And>u. end_cost u u = 0" by (simp add: end_cost_def)
  show "\<And>u v. end_cost u v = end_cost v u" by (auto simp: end_cost_def)
  show "\<And>u v w. end_cost u w \<le> end_cost u v + end_cost v w" by (auto simp: end_cost_def)
  show "\<And>x y. x \<noteq> y \<Longrightarrow> eventually (\<lambda>n. view n x \<noteq> view n y) sequentially" by (rule separation)
  fix N b
  assume a: "follows (\<lambda>n. {..2*n}) truncate N b"
  obtain x y where e: "\<forall>i. truncate (N+i) (b i) = view (N+i) x \<and>
                truncate (N+i) (Suc (b i)) = view (N+i) y" and d: "end_cost x y=0"
    using all_infinite_branches[OF a] by blast
  show "\<exists>x y q. (\<forall>i. truncate (N+i) (b i) = view (N+i) x \<and>
                truncate (N+i) (Suc (b i)) = view (N+i) y) \<and>
                ((\<lambda>_. (0::real)) \<longlongrightarrow> q) sequentially \<and> end_cost x y \<le> q"
    by (rule exI[of _ x], rule exI[of _ y], rule exI[of _ 0]) (simp add: e d)
qed

lemma telescope:
  "odd (card (crosses {..<m} f (\<lambda>i. f (Suc i)) U)) = ((f 0 \<in> U) \<noteq> (f m \<in> U))"
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have e: "{..<Suc m} = insert m {..<m}" by auto
  show ?case unfolding e by (subst odd_insert) (simp, simp, simp only: Suc.IH, blast)
qed

lemma boundaries_survive:
  "ends_at {..<2*n} (truncate n) (\<lambda>i. truncate n (Suc i)) (view n (Some 0)) (view n None)"
  unfolding ends_at_def telescope by (simp add: view_def truncate_def)

lemma projections_survive:
  "(i\<in>{..<2*n}) = odd (card {j\<in>{..<2*Suc n}. truncate n j=i})"
proof (cases "i<2*n")
  case True
  have eq: "{j\<in>{..<2*Suc n}. truncate n j=i} = {i}"
    using True by (auto simp: truncate_def min_def; presburger)
  show ?thesis unfolding eq by (simp add: True)
next
  case False
  have eq: "{j\<in>{..<2*Suc n}. truncate n j=i} =
         (if i=2*n then {2*n,Suc (2*n)} else {})"
    using False by (auto simp: truncate_def min_def; presburger)
  show ?thesis unfolding eq by (simp add: False)
qed

lemma covers_survive: "{..<2*n} \<subseteq> truncate n ` {..<2*Suc n}"
proof
  fix i assume i: "i \<in> {..<2*n}"
  have "truncate n i=i" using i by (simp add: truncate_def)
  thus "i\<in>truncate n ` {..<2*Suc n}" using i by (intro image_eqI[of i "truncate n" i]) auto
qed

theorem escaped_bound:
  "(\<forall>n. {..<2*n} \<subseteq> {..2*n::nat} \<and> finite {..<2*n} \<and>
      {..<2*n} \<subseteq> truncate n ` {..<2*Suc n} \<and>
      ends_at {..<2*n} (truncate n) (\<lambda>i. truncate n (Suc i)) (view n (Some 0)) (view n None) \<and>
      (\<Sum>i<2*n. (0::real)) \<le> 0) \<and>
   (\<not> (\<exists>B. \<forall>n::nat. card {..<2*n} \<le> B)) \<and>
   \<not> end_cost (Some 0) None \<le> 0"
proof -
  have unb: "\<not> (\<exists>B. \<forall>n::nat. card {..<2*n} \<le> B)"
  proof
    assume "\<exists>B. \<forall>n::nat. card {..<2*n} \<le> B"
    then obtain B where b: "\<forall>n::nat. card {..<2*n} \<le> B" by blast
    show False using b[rule_format, of "Suc B"] by simp
  qed
  show ?thesis using unb covers_survive boundaries_survive
    by (simp add: end_cost_def; auto)
qed

end
