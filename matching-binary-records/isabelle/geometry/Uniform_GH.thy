theory Uniform_GH
  imports Exact_Tests
begin

section \<open>The floor formula for Gromov–Hausdorff distance\<close>

lemma coded_lower:
  assumes d: "unit_pseudometric d" and P: "presents d F" and k: "0<k"
    and hit: "admission (space_table F k x) (space_table F k y) t"
  shows "lifted k d x y \<le> t"
proof (cases "t<1")
  case False
  have unit: "d x y \<le> 1" using d unfolding unit_pseudometric_def by blast
  have low: "1 / real k \<le> 1" using k by (simp add: divide_le_eq)
  show ?thesis using unit low False unfolding lifted_def by auto
next
  case True
  interpret C: closed_prices d F by (rule correct_branches[OF d P])
  obtain D where ch: "checks F k x y t D" using one_empty_branch[OF hit True] by blast
  interpret M: matched_path F k x y t D by standard (rule ch, rule k, rule True)
  have low: "d x y \<le> t"
  proof (rule C.prefix.changes_bound[where D=D and g=decode and B=k])
    show "\<And>n i. i \<in> D n \<Longrightarrow> decode n i \<in> front n ` F" by (rule M.valid_node)
    show "\<And>n. finite (D n)" by (rule M.fin)
    show "\<And>n. card (D n) \<le> k" by (rule M.cap)
    show "\<And>n a. odd (card {i\<in>D n. decode n i = a}) =
           odd (card {j\<in>D (Suc n). front n (decode (Suc n) j)=a})" by (rule M.nodes)
    show "\<And>n. ends_at (D n) ((\<lambda>a. front n (source a)) \<circ> decode n)
       ((\<lambda>a. front n (target a)) \<circ> decode n) (front n x) (front n y)" by (rule M.endpoints)
    show "\<And>n a. a \<in> front n ` F \<Longrightarrow> 0 \<le> rate n a" by (simp add: rate_def)
    show "\<And>n. (\<Sum>i\<in>D n. rate n (decode n i)) \<le> t" by (rule M.bill)
  qed
  show ?thesis using low M.triggered hit unfolding lifted_def admission_def by auto
qed

abbreviation model :: "gates \<Rightarrow> nat \<Rightarrow> vertex \<Rightarrow> packet room \<Rightarrow> packet room \<Rightarrow> real" where
  "model A k x \<equiv> space_table (certificates A) k x"

theorem exact_floor:
  assumes d: "unit_pseudometric d" and a: "sublevel_trees d A" and k: "0<k"
  shows "gh (model A k x) (model A k y) =
    (if x=y then 0 else max (1/real k) (d x y))"
proof -
  have P: "presents d (certificates A)" by (rule closed_presentation[OF d a])
  show ?thesis using realised_gh[OF admission_hit[OF P k] coded_lower[OF d P k], of x y]
    unfolding lifted_def .
qed

theorem uniform_error:
  assumes d: "unit_pseudometric d" and a: "sublevel_trees d A" and k: "0<k"
  shows "d x y \<le> gh (model A k x) (model A k y)"
    "gh (model A k x) (model A k y) \<le> d x y + 1/real k"
proof -
  have diag: "\<And>u. d u u=0" and pos: "0\<le>d x y" using d unfolding unit_pseudometric_def by blast+
  show "d x y \<le> gh (model A k x) (model A k y)"
    by (simp add: exact_floor[OF d a k] diag)
  have n: "0 \<le> 1/real k" by simp
  show "gh (model A k x) (model A k y) \<le> d x y + 1/real k"
    using n pos unfolding exact_floor[OF d a k] by (auto; linarith)
qed

lemma countable_table: "inj (to_nat :: packet room \<Rightarrow> nat)" by (rule inj_to_nat)

theorem genuine_metrics:
  "model A k x u u = 0"
  "u\<noteq>v \<Longrightarrow> 28 \<le> model A k x u v \<and> model A k x u v \<le> 50"
  "model A k x u v = model A k x v u"
  "model A k x u v \<le> model A k x u w + model A k x w v"
  by (rule table_diag, rule bounds_table[OF report_bounds], assumption, rule table_swap,
      rule table_triangle[OF report_bounds])

lemma report_local:
  assumes eq: "front (length xs - 2) x = front (length xs - 2) y"
  shows "report F k x xs i = report F k y xs i"
proof -
  have local: "meter k x (length xs-2) U V a = meter k y (length xs-2) U V a" for U V a
    by (cases a rule: dial_cases) (simp_all add: eq)
  show ?thesis by (simp add: report_def Let_def local)
qed

theorem finite_dependence:
  "\<exists>n. \<forall>x y. front n x = front n y \<longrightarrow> model A k x u v = model A k y u v"
proof -
  have step: "\<exists>n. \<forall>x y. front n x = front n y \<longrightarrow>
      link (report F k x) i xs = link (report F k y) i xs" for F i xs
  proof (rule exI[of _ "length xs-2"], intro allI impI)
    fix x y :: vertex
    assume e: "front (length xs-2) x = front (length xs-2) y"
    show "link (report F k x) i xs = link (report F k y) i xs"
      by (simp only: link_def report_local[OF e])
  qed
  show ?thesis by (cases u; cases v; simp add: step)
qed
end

