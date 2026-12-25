theory Plane_Groups
  imports Complex_Main "HOL-Library.Product_Plus"
begin

section \<open>Incidences of a pencil of lines through the origin\<close>

locale pencil =
  fixes U :: "'a set" and L :: "'a set set" and origin :: "'a" and p :: nat
  assumes fU: "finite U" and fL: "finite L"
    and orig: "origin \<in> U" and pos: "p > 0"
    and area: "card U = p * p"
    and lines: "\<And>J. J \<in> L \<Longrightarrow> J \<subseteq> U \<and> card J = p"
    and through: "\<And>x. x \<in> U \<Longrightarrow> card {J \<in> L. x \<in> J} = (if x=origin then Suc p else 1)"

section \<open>Finite additive subgroups and their sums\<close>

definition cell :: "'g::ab_group_add set \<Rightarrow> bool" where
  "cell W \<longleftrightarrow> finite W \<and> 0\<in>W \<and> (\<forall>u\<in>W. -u\<in>W) \<and> (\<forall>u\<in>W. \<forall>v\<in>W. u+v\<in>W)"

definition plus_set :: "'g::ab_group_add set \<Rightarrow> 'g set \<Rightarrow> 'g set" where
  "plus_set W J = (\<lambda>(x,w). x+w) ` (J \<times> W)"

lemma zero_cell [simp]: "cell {0}" by (simp add: cell_def)

lemma plus_cell:
  assumes "cell W" "cell J"
  shows "cell (plus_set W J)"
proof -
  have finite: "finite (plus_set W J)" using assms by (simp add: plus_set_def cell_def)
  have zero: "0\<in>plus_set W J"
    using assms by (auto simp: plus_set_def cell_def intro!: image_eqI[of _ _ "(0,0)"])
  have inv: "\<And>x w. x\<in>J \<Longrightarrow> w\<in>W \<Longrightarrow> -(x+w)\<in>plus_set W J"
  proof -
    fix x w assume mem: "x \<in> J" "w \<in> W"
    have "(-x,-w) \<in> J \<times> W" using assms mem unfolding cell_def by blast
    then show "-(x+w)\<in>plus_set W J" unfolding plus_set_def by (intro image_eqI[of _ _ "(-x,-w)"]) auto
  qed
  have sum: "\<And>x w y z. x\<in>J \<Longrightarrow> w\<in>W \<Longrightarrow> y\<in>J \<Longrightarrow> z\<in>W \<Longrightarrow> (x+w)+(y+z)\<in>plus_set W J"
  proof -
    fix x w y z assume mem: "x \<in> J" "w \<in> W" "y \<in> J" "z \<in> W"
    have "(x+y,w+z) \<in> J \<times> W" using assms mem unfolding cell_def by blast
    then show "(x+w)+(y+z)\<in>plus_set W J" unfolding plus_set_def
      by (intro image_eqI[of _ _ "(x+y,w+z)"]) (auto simp: algebra_simps)
  qed
  show ?thesis unfolding cell_def
    by (intro conjI finite zero ballI) (unfold plus_set_def, auto intro: inv[unfolded plus_set_def] sum[unfolded plus_set_def])
qed

end
