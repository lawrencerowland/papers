theory Height_Tags
  imports Many_Copies
begin

section \<open>Coding heights and the finite tags\<close>

definition floorN :: "nat \<Rightarrow> nat" where
  "floorN n = (\<Sum>h<n. height h)"

lemma floor_step:
  "floorN (Suc n) = floorN n + height n"
  by (simp add: floorN_def sum.lessThan_Suc)

lemma floor_gap:
  "n<m \<Longrightarrow> floorN n + height n \<le> floorN m"
  by (subst floor_step[symmetric], unfold floorN_def, rule sum_mono2) auto

lemma level_unique:
  assumes "t<height n" "s<height m" "floorN n + t = floorN m + s"
  shows "n=m \<and> t=s"
proof -
  have "\<not>n<m" using floor_gap[of n m] assms by linarith
  moreover have "\<not>m<n" using floor_gap[of m n] assms by linarith
  ultimately have "n=m" by simp
  then show ?thesis using assms(3) by simp
qed

definition factorN :: nat where "factorN = 52 * degreeN"

definition subtag :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat" where
  "subtag a b g = (if a then 26 else 0) + (if b then 13 else 0) + g"

lemma subtag_bound: "subtag a b (grade n c) < 52"
  using grade_bound[of n c] by (auto simp: subtag_def)

lemma subtag_unique:
  assumes e: "subtag a b (grade n c) = subtag d f (grade m l)"
  shows "a=d \<and> b=f \<and> grade n c = grade m l"
  using e grade_bound[of n c] grade_bound[of m l] by (auto simp: subtag_def split: if_splits)

fun tag :: "nat \<Rightarrow> station \<Rightarrow> nat" where
  "tag c ((u,j,t),a,k,b) = 52*j + subtag a b (grade (length u) c)"

lemma tag_bound: "valid x \<Longrightarrow> tag c x < factorN"
proof -
  obtain u j t a k b where x: "x = ((u,j,t),a,k,b)" by (cases x) auto
  assume h: "valid x"
  have bound: "j<degreeN" using h by (simp add: x)
  show "tag c x < factorN"
    using bound subtag_bound[of a b "length u" c]
    by (simp only: x tag.simps factorN_def)
qed

lemma unpack:
  fixes a b u v k :: nat
  assumes aa: "a<k" and bb: "b<k" and eq: "k*u+a=k*v+b"
  shows "u=v \<and> a=b"
proof -
  have u: "\<not>u<v"
  proof
    assume "u<v"
    then have "k * Suc u \<le> k*v" by (intro mult_le_mono2 Suc_leI)
    then show False using aa eq by simp
  qed
  have v: "\<not>v<u"
  proof
    assume "v<u"
    then have "k * Suc v \<le> k*u" by (intro mult_le_mono2 Suc_leI)
    then show False using bb eq by simp
  qed
  have "u=v" using u v by simp
  then show ?thesis using eq by simp
qed

fun plane :: "bool \<Rightarrow> nat \<Rightarrow> station \<Rightarrow> nat" where
  "plane h c ((u,j,t),a,k,b) = track h u j t k + translateN c"

fun altitude :: "station \<Rightarrow> nat" where
  "altitude ((u,j,t),a,k,b) = floorN (length u)+t"

type_synonym lattice = "int \<times> int \<times> int"

definition locate :: "nat \<Rightarrow> station \<Rightarrow> lattice" where
  "locate c x = (int (plane False c x), int (plane True c x), int (factorN * altitude x + tag c x))"

lemma same_plane:
  assumes "locate c x=locate l y"
  shows "plane h c x=plane h l y"
  using assms by (cases h) (simp_all add: locate_def)

lemma same_altitude:
  assumes x: "valid x" and y: "valid y" and eq: "locate c x=locate l y"
  shows "altitude x = altitude y \<and> tag c x=tag l y"
  by (rule unpack[OF tag_bound[OF x] tag_bound[OF y]]) (use eq in \<open>simp add: locate_def del: of_nat_mult of_nat_add\<close>)

end
