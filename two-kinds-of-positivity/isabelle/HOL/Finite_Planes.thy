theory Finite_Planes
  imports Plane_Groups
begin

section \<open>An embedded plane over any finite field supplies the required options\<close>

locale finite_plane =
  fixes embed :: "'p::{finite,field} \<times> 'p \<Rightarrow> 'g::ab_group_add"
  assumes inj: "inj embed" and add: "\<And>x y. embed (x+y) = embed x + embed y"
begin

fun ray :: "'p option \<Rightarrow> 'p \<Rightarrow> 'p \<times> 'p" where
  "ray None t = (0,t)"
| "ray (Some a) t = (t,a*t)"

definition direction :: "'p \<times> 'p \<Rightarrow> 'p option" where
  "direction v = (if fst v = 0 then None else Some (snd v / fst v))"

definition line :: "'p option \<Rightarrow> 'g set" where
  "line a = (\<lambda>t. embed (ray a t)) ` UNIV"

lemma zero [simp]: "embed 0 = 0" using add[of 0 0] by simp
lemma zero_in: "0 \<in> line a"
  unfolding line_def by (intro image_eqI[of _ _ 0]) (cases a, simp_all add: zero_prod_def[symmetric])
lemma negative: "embed (-x) = -embed x"
  using add[of "-x" x] by (simp add: eq_neg_iff_add_eq_0[symmetric])

lemma ray_inj: "inj (\<lambda>t. embed (ray a t))"
  by (cases a) (auto simp: inj_on_def dest: injD[OF inj])

lemma direction_ray: "t \<noteq> 0 \<Longrightarrow> direction (ray a t) = a"
  by (cases a) (simp_all add: direction_def)
lemma ray_direction: "\<exists>t. ray (direction v) t = v"
  by (cases v) (auto simp: direction_def)

lemma one_line:
  assumes v: "v \<noteq> 0" and belongs: "embed v \<in> line a"
  shows "direction v = a"
proof -
  obtain t where t: "embed v = embed (ray a t)" using belongs unfolding line_def by blast
  have eq: "v = ray a t" by (rule injD[OF inj t])
  have "t \<noteq> 0" using v eq by (cases a) (auto simp: zero_prod_def)
  then show ?thesis by (simp add: eq direction_ray)
qed

lemma distinct: "inj line"
proof (rule injI)
  fix a b assume ab: "line a = line b"
  have inb: "embed (ray a 1) \<in> line b" unfolding ab[symmetric] unfolding line_def by blast
  have nz: "ray a 1 \<noteq> 0" by (cases a) (simp_all add: zero_prod_def)
  have "direction (ray a 1) = b" using one_line[OF nz inb] .
  then show "a = b" by (simp add: direction_ray)
qed

lemma cell_plane: "cell (range embed)"
proof -
  have z: "0 \<in> range embed" by (metis rangeI zero)
  have n: "\<And>x. -embed x \<in> range embed" by (metis rangeI negative)
  have s: "\<And>x y. embed x + embed y \<in> range embed" by (metis rangeI add)
  show ?thesis unfolding cell_def by (intro conjI finite_imageI finite_UNIV z ballI)
    (elim imageE, simp add: n, elim imageE, simp add: s)
qed

lemma cell_line: "cell (line a)"
proof -
  have ar: "\<And>s t. ray a s + ray a t = ray a (s+t)" by (cases a) (simp_all add: distrib_left)
  have nr: "\<And>s. -ray a s = ray a (-s)" by (cases a) simp_all
  have cl: "\<And>s. embed (ray a s) \<in> line a" unfolding line_def by blast
  have n: "\<And>s. -embed (ray a s) \<in> line a" by (metis negative nr cl)
  have s: "\<And>t u. embed (ray a t) + embed (ray a u) \<in> line a" by (metis add ar cl)
  have ct: "finite (line a)" by (simp add: line_def)
  show ?thesis unfolding cell_def by (intro conjI ct zero_in ballI)
    (unfold line_def, auto intro: n[unfolded line_def] s[unfolded line_def])
qed

lemma line_count: "card (range line) = Suc (card (UNIV::'p set))"
proof -
  have uni: "UNIV = insert None (range (Some::'p \<Rightarrow> 'p option))"
    by (auto, case_tac x, auto)
  have eq: "card (range line) = (card (UNIV::'p option set))" by (rule card_image[OF distinct])
  also have "\<dots> = Suc (card (UNIV::'p set))" by (subst uni) (simp add: card_image)
  finally show ?thesis .
qed

lemma incidences:
  assumes x: "x \<in> range embed"
  shows "card {J\<in>range line. x\<in>J} = (if x=0 then Suc (card (UNIV::'p set)) else 1)"
proof (cases "x=0")
  case True
  have "{J\<in>range line. x\<in>J}=range line" using True zero_in by auto
  then show ?thesis using True line_count by simp
next
  case False
  obtain v where v: "x = embed v" using x by blast
  have nz: "v \<noteq> 0" using False v by auto
  obtain t where t: "ray (direction v) t = v" using ray_direction by blast
  have inc: "x \<in> line (direction v)" unfolding line_def by (intro image_eqI[of _ _ t]) (simp_all add: t v)
  have eq: "{J\<in>range line. x\<in>J} = {line (direction v)}"
  proof
    show "{J\<in>range line. x\<in>J} \<subseteq> {line (direction v)}"
      using one_line[OF nz] v by auto
    show "{line (direction v)} \<subseteq> {J\<in>range line. x\<in>J}" using inc by auto
  qed
  then show ?thesis using False by simp
qed

theorem plane_pencil: "pencil (range embed) (range line) 0 (card (UNIV::'p set))"
proof
  show "finite (range embed)" "finite (range line)" "0 < (card (UNIV::'p set))" by (simp_all add: card_gt_0_iff)
  show "0 \<in> range embed" by (metis rangeI zero)
  show "card (range embed) = (card (UNIV::'p set)) * (card (UNIV::'p set))"
    by (subst card_image[OF inj]) (use card_cartesian_product[of "UNIV::'p set" "UNIV::'p set"] in simp)
  fix J assume "J\<in>range line"
  then obtain a where a: "J=line a" by blast
  have "card (line a) = (card (UNIV::'p set))" unfolding line_def by (rule card_image[OF ray_inj])
  moreover have "line a \<subseteq> range embed" unfolding line_def by auto
  ultimately show "J \<subseteq> range embed \<and> card J = (card (UNIV::'p set))" by (simp add: a)
next
  show "\<And>x. x\<in>range embed \<Longrightarrow> card {J\<in>range line. x\<in>J} = (if x=0 then Suc (card (UNIV::'p set)) else 1)"
    by (rule incidences)
qed

end
end
