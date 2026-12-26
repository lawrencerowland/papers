theory Active_Levels
  imports Stations
begin

section \<open>The free digits carry the flow\<close>

definition active :: "directions list \<Rightarrow> node set" where
  "active z = {u. map fst u = z}"

lemma active_iff [simp]: "u\<in>active z \<longleftrightarrow> map fst u=z" by (simp add: active_def)

lemma active_len: "u\<in>active z \<Longrightarrow> length u=length z"
  by (metis active_iff length_map)

lemma active_empty [simp]: "active [] = {[]}" by auto

lemma active_snoc:
  "active (z@[a]) = (\<lambda>(u,d). u@[(a,d)]) ` (active z \<times> UNIV)"
proof (rule set_eqI)
  fix u::node
  show "u\<in>active (z@[a]) \<longleftrightarrow> u\<in>(\<lambda>(u,d). u@[(a,d)]) ` (active z \<times> UNIV)"
    by (cases u rule: rev_cases) (auto simp: image_iff)
qed

lemma inj_child: "inj_on (\<lambda>(u,d). u@[(a,d)]) A"
  by (auto simp: inj_on_def)

lemma active_finite [simp]: "finite (active z)"
  by (induction z rule: rev_induct) (simp_all add: active_snoc)

lemma active_card: "card (active z) = routes^length z"
  by (induction z rule: rev_induct)
     (simp_all add: active_snoc card_image[OF inj_child] card_cartesian_product card_extra mult.commute)

lemma sum_children:
  "(\<Sum>v\<in>active (z@[a]). F v) = (\<Sum>u\<in>active z. \<Sum>d\<in>UNIV. F (u@[(a,d)]))"
  by (simp only: active_snoc sum.reindex[OF inj_child] sum.cartesian_product' o_apply prod.case)

definition at_node :: "node \<Rightarrow> station" where
  "at_node u = base (u,0,0)"

lemma at_node_inj [simp]: "at_node u=at_node v \<longleftrightarrow> u=v"
  by (simp add: at_node_def base_def)

definition density where
  "density S z = (\<Sum>u\<in>active z. mark S (at_node u)) / widthN (length z)"

lemma density_full:
  assumes all: "\<And>u. u\<in>active z \<Longrightarrow> at_node u\<in>S"
  shows "density S z = 1"
proof -
  have "(\<Sum>u\<in>active z. mark S (at_node u)) = (\<Sum>u\<in>active z. 1)"
    by (intro sum.cong refl) (simp only: mark_def all if_True)
  also have "\<dots> = widthN (length z)" by (simp add: widthN_def active_card)
  finally show ?thesis using less_imp_neq[OF width_pos[of "length z"], symmetric]
    by (simp add: density_def)
qed

lemma density_missing:
  assumes all: "\<And>u. u\<in>active z \<Longrightarrow> at_node u\<notin>S"
  shows "density S z = 0"
proof -
  have "(\<Sum>u\<in>active z. mark S (at_node u)) = 0"
    by (intro sum.neutral ballI) (simp only: mark_def all if_False)
  then show ?thesis by (simp add: density_def)
qed

end
