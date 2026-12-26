theory Tree_Segments
  imports Active_Levels
begin

section \<open>The route to a particular child\<close>

definition horizontal :: "node \<Rightarrow> nat \<Rightarrow> link" where
  "horizontal u k = ((u,k,0),True)"

definition vertical :: "node \<Rightarrow> digit \<Rightarrow> nat \<Rightarrow> link" where
  "vertical u d t = ((u,port d,t),False)"

definition branch :: "node \<Rightarrow> digit \<Rightarrow> link set" where
  "branch u d = horizontal u ` {..<port d} \<union> vertical u d ` {..<height (length u)}"

lemma branch_finite [simp]: "finite (branch u d)" by (simp add: branch_def)

lemma branch_origin:
  "e\<in>branch u d \<Longrightarrow> source e=u"
  by (auto simp: source_def branch_def horizontal_def vertical_def)

lemma branch_enabled: "e\<in>branch u d \<Longrightarrow> e\<in>E"
  by (auto simp: branch_def horizontal_def vertical_def)
     (meson Suc_leI le_less_trans less_trans port_bound)+

lemma segment_sum:
  "(\<Sum>e\<in>branch u d. F e) =
    (\<Sum>k<port d. F (horizontal u k)) + (\<Sum>t<height (length u). F (vertical u d t))"
proof -
  have h: "inj_on (horizontal u) A" for A by (simp add: horizontal_def inj_on_def)
  have v: "inj_on (vertical u d) A" for A by (simp add: vertical_def inj_on_def)
  have dis: "horizontal u ` {..<port d} \<inter> vertical u d ` {..<height (length u)} = {}"
    by (auto simp: horizontal_def vertical_def)
  show ?thesis by (simp only: branch_def sum.union_disjoint[OF _ _ dis, OF finite_imageI[OF finite_lessThan] finite_imageI[OF finite_lessThan]]
       sum.reindex[OF h] sum.reindex[OF v] o_def)
qed

lemma wire_sum:
  "(\<Sum>t<height (length u). model.diff (vertical u d t) S) =
    mark S (base (u,port d,0)) - mark S (at_node (u@[d]))"
proof -
  let ?h = "height (length u)"
  let ?f = "\<lambda>t. if t=?h then mark S (at_node (u@[d])) else mark S (base (u,port d,t))"
  have eq: "model.diff (vertical u d t) S = ?f t - ?f (Suc t)" if t: "t< ?h" for t
    using t by (auto simp: model_diff vertical_def at_node_def)
  have "(\<Sum>t< ?h. model.diff (vertical u d t) S) = (\<Sum>t< ?h. ?f t - ?f (Suc t))"
    by (intro sum.cong refl eq) simp
  then show ?thesis
    using sum_lessThan_telescope'[of ?f ?h] less_imp_neq[OF height_pos[of "length u"]] by simp
qed

lemma port_sum:
  "(\<Sum>k<port d. model.diff (horizontal u k) S) =
    mark S (at_node u) - mark S (base (u,port d,0))"
  using sum_lessThan_telescope'[of "\<lambda>k. mark S (base (u,k,0))" "port d"]
  by (simp add: model_diff horizontal_def at_node_def)

lemma branch_sum:
  "(\<Sum>e\<in>branch u d. model.diff e S) = mark S (at_node u) - mark S (at_node (u@[d]))"
  by (simp only: segment_sum wire_sum port_sum)

lemma branch_card:
  "card (branch u d) \<le> degreeN + height (length u)"
proof -
  have "card (branch u d) = port d + height (length u)"
    using segment_sum[where u=u and d=d and F="\<lambda>_. 1::nat"] by simp
  then show ?thesis using less_imp_le[OF port_bound[of d]] by simp
qed

end
