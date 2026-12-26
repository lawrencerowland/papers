theory Tree_Obstruction
  imports Conservation
begin

section \<open>A finite test with no almost invariant samples\<close>

definition anchors :: "nat \<Rightarrow> station set" where
  "anchors n = at_node ` wordsN n"

lemma anchors_finite [simp]: "finite (anchors n)"
  by (simp add: anchors_def)

definition depth :: "station \<Rightarrow> nat" where
  "depth x = length (fst (fst x))"

lemma node_depth [simp]: "depth (at_node u) = length u"
  by (simp add: depth_def at_node_def base_def)

lemma last_level:
  assumes w: "finite W" and s: "\<And>S. S\<in>W \<Longrightarrow> finite S"
  obtains H where "N\<le>H" "\<And>S x. S\<in>W \<Longrightarrow> x\<in>S \<Longrightarrow> depth x < H"
proof -
  let ?U = "depth ` \<Union>W"
  have f: "finite ?U" by (rule finite_imageI, rule finite_Union) (use w s in auto)
  have h: "depth x < Suc (max N (Max ?U))" if "S\<in>W" "x\<in>S" for S x
  proof -
    have "depth x \<le> Max ?U" by (rule Max_ge[OF f]) (use that in auto)
    then show ?thesis by simp
  qed
  show thesis by (rule that[OF _ h]) simp
qed

lemma anchored_flow:
  assumes w: "finite W" and s: "\<And>S. S\<in>W \<Longrightarrow> finite S \<and> anchors N \<subseteq> S"
  shows "\<exists>H. \<forall>S\<in>W. \<forall>z. length z=H \<longrightarrow>
    1\<le>(\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. model.net chosen n i S (take (Suc n) z))"
proof -
  obtain H where le: "N\<le>H" and bound: "\<And>S x. S\<in>W \<Longrightarrow> x\<in>S \<Longrightarrow> depth x < H"
    by (rule last_level[OF w, where N=N]) (use s in auto)
  show ?thesis
  proof (intro exI[of _ H] ballI allI impI)
    fix S and z :: "directions list"
    assume a: "S\<in>W" and b: "length z=H"
    have first: "density S (take N z) = 1"
    proof (rule density_full)
      fix u assume h: "u\<in>active (take N z)"
      have "length u=N" using active_len[OF h] b le by simp
      then have "at_node u \<in> anchors N" by (auto simp: anchors_def)
      then show "at_node u\<in>S" using s[OF a] by auto
    qed
    have last: "density S z = 0"
    proof (rule density_missing)
      fix u assume h: "u\<in>active z"
      show "at_node u \<notin> S" using active_len[OF h] b bound[OF a, of "at_node u"] by auto
    qed
    show "1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. model.net chosen n i S (take (Suc n) z))"
      by (simp only: route_conservation[OF b le] first last)
  qed
qed

theorem tree_obstruction: "\<not> allows_samples (moves move)"
  by (rule model.rail_obstruction[where A=chosen and K=anchors and firstN=128])
     (auto intro: chosen_bundle anchored_flow)

end
