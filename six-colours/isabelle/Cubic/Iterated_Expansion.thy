theory Iterated_Expansion
  imports Extensive_Mean
begin

section \<open>Passing from a small expansion to a doubling\<close>

definition mass_perm :: "('x set set \<Rightarrow> real) \<Rightarrow> ('x \<Rightarrow> 'x) \<Rightarrow> bool" where
  "mass_perm mu g \<longleftrightarrow> bij g \<and> (\<forall>A\<subseteq>Pfin. mu (image g ` A) = mu A)"

lemma mass_perm_id [simp]: "mass_perm mu id"
  by (simp add: mass_perm_def image_id[abs_def])

lemma mass_perm_comp:
  assumes g: "mass_perm mu g" and h: "mass_perm mu h"
  shows "mass_perm mu (g \<circ> h)"
proof -
  have bij: "bij (g \<circ> h)" by (rule bij_comp) (use g h in \<open>auto simp: mass_perm_def\<close>)
  have eq: "mu (image (g \<circ> h) ` A) = mu A" if a: "A\<subseteq>Pfin" for A
  proof -
    have sub: "image h ` A\<subseteq>Pfin" using a by auto
    have "mu (image (g \<circ> h) ` A) = mu (image g ` image h ` A)"
      by (simp add: image_image o_def)
    also have "\<dots> = mu (image h ` A)" using g sub unfolding mass_perm_def by blast
    also have "\<dots> = mu A" using h a unfolding mass_perm_def by blast
    finally show ?thesis .
  qed
  show ?thesis unfolding mass_perm_def by (intro conjI bij allI impI eq)
qed

lemma expand_cone:
  assumes d: "finite D" "id\<in>D" "\<And>g. g\<in>D \<Longrightarrow> bij g"
    and k: "finite K" and j: "finite J"
  obtains L where "finite L" "cone L \<subseteq> cone K"
     "\<And>W. W\<subseteq>cone L \<Longrightarrow> expands D W \<subseteq> cone J"
proof -
  let ?L = "K \<union> (\<Union>g\<in>D. inv g ` J)"
  have f: "finite ?L" using k j d(1) by simp
  have sub: "cone ?L\<subseteq>cone K" by auto
  show thesis
  proof (rule that[OF f sub], rule subsetI)
    fix W s assume W: "W\<subseteq>cone ?L" and a: "s\<in>expands D W"
    then obtain g t where g: "g\<in>D" "t\<in>W" "s=g ` t" using expands_iff[THEN iffD1, OF a] by blast
    have t: "finite t" "?L \<subseteq> t" using subsetD[OF W g(2)] by simp_all
    have r: "J\<subseteq>g ` t"
    proof
      fix x assume "x\<in>J"
      then have "inv g x\<in>?L" using g(1) by auto
      then have "inv g x\<in>t" using t by auto
      then show "x\<in>g ` t" by (rule image_eqI[where x="inv g x", rotated])
        (simp add: surj_f_inv_f[OF bij_is_surj[OF d(3)[OF g(1)]]])
    qed
    show "s\<in>cone J" by (simp add: g(3) t(1) r)
  qed
qed

lemma amplify:
  fixes r::real
  assumes d: "finite D" "id\<in>D" "\<And>g. g\<in>D \<Longrightarrow> mass_perm mu g"
    and k: "finite K" and r: "0\<le>r"
    and h: "\<And>W. W\<subseteq>cone K \<Longrightarrow> finite W \<Longrightarrow> r * real (card W) \<le> real (card (expands D W))"
  shows "\<exists>H J. finite H \<and> (\<forall>g\<in>H. mass_perm mu g) \<and> finite J \<and>
      (\<forall>W\<subseteq>cone J. finite W \<longrightarrow> r^n * real (card W) \<le> real (card (expands H W)))"
proof (induction n)
  case 0
  have x: "expands {id} W=W" for W::"'a set set"
    by (simp add: expands_def reach_def image_id[abs_def])
  show ?case by (rule exI[of _ "{id}"], rule exI[of _ "{}"]) (simp add: x id_def[symmetric])
next
  case (Suc n)
  then obtain H J where H: "finite H" "\<forall>g\<in>H. mass_perm mu g" and J: "finite J"
    and up: "\<forall>W\<subseteq>cone J. finite W \<longrightarrow> r^n * real (card W) \<le> real (card (expands H W))"
    by auto
  have bij: "bij g" if "g\<in>D" for g using d(3)[OF that] unfolding mass_perm_def by simp
  obtain L where L: "finite L" "cone L\<subseteq>cone K" "\<And>W. W\<subseteq>cone L \<Longrightarrow> expands D W\<subseteq>cone J"
    by (rule expand_cone[OF d(1,2) _ k J]) (rule bij, assumption, rule that, assumption+)
  let ?G = "{g \<circ> h |g h. g\<in>H \<and> h\<in>D}"
  have ok: "\<forall>g\<in>?G. mass_perm mu g" using H(2) by (auto intro: mass_perm_comp d(3))
  show ?case
  proof (rule exI[of _ ?G], rule exI[of _ L],
      intro conjI comp_image_finite H(1) d(1) ok L(1) allI impI)
    fix W assume w: "W\<subseteq>cone L" and f: "finite W"
    have "r^Suc n * real (card W) = r^n * (r * real (card W))" by (simp add: ac_simps)
    also have "\<dots> \<le> r^n * real (card (expands D W))"
      by (intro mult_left_mono h f zero_le_power r subset_trans[OF w L(2)])
    also have "\<dots> \<le> real (card (expands H (expands D W)))"
      using up[THEN spec, THEN mp, OF L(3)[OF w], THEN mp, OF expands_finite[OF d(1) f]] .
    also have "\<dots> = real (card (expands ?G W))" by (simp only: twice_expands)
    finally show "r^Suc n * real (card W) \<le> real (card (expands ?G W))" .
  qed
qed

end
