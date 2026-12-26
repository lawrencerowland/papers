theory Nearby
  imports Lattice_Injection
begin

section \<open>Controlling distances before adding the tags\<close>

definition near :: "nat \<Rightarrow> station \<Rightarrow> station \<Rightarrow> bool" where
  "near m x y \<longleftrightarrow>
     altitude x \<le> altitude y + m \<and> altitude y \<le> altitude x + m \<and>
     (\<forall>b c. plane b c x \<le> plane b c y + m \<and> plane b c y \<le> plane b c x + m)"

lemma near_refl [simp]: "near m x x" by (simp add: near_def)

lemma near_comm: "near m x y \<Longrightarrow> near m y x"
  by (auto simp: near_def)

lemma near_add:
  assumes "near m x y" "near n y z"
  shows "near (m+n) x z"
proof -
  have a: "altitude x \<le> altitude z + (m+n)" "altitude z \<le> altitude x + (m+n)"
    using assms unfolding near_def by linarith+
  have f: "plane b c x \<le> plane b c z + (m+n) \<and> plane b c z \<le> plane b c x + (m+n)" for b c
  proof -
    have u: "plane b c x \<le> plane b c y + m \<and> plane b c y \<le> plane b c x + m"
      using assms(1) unfolding near_def by blast
    have v: "plane b c y \<le> plane b c z + n \<and> plane b c z \<le> plane b c y + n"
      using assms(2) unfolding near_def by blast
    show ?thesis using u v by linarith
  qed
  show ?thesis by (simp only: near_def a f) simp
qed

lemma base_position:
  "plane b c (base (u,j,t)) = along b u j t + translateN c"
  "altitude (base (u,j,t)) = floorN (length u)+t"
  by (simp_all add: base_def track_def)

lemma port_near: "near 2 (base (u,j,0)) (base (u,Suc j,0))"
  by (simp add: near_def base_position)

lemma wire_near: "near 2 (base (u,j,t)) (base (u,j,Suc t))"
proof -
  have a: "along b u j t + translateN c \<le> along b u j (Suc t) + translateN c + 2 \<and>
    along b u j (Suc t) + translateN c \<le> along b u j t + translateN c + 2" for b c
    using along_close[of b u j t] by linarith
  show ?thesis by (simp only: near_def base_position a) simp
qed

lemma at_join:
  "plane b c (base (u,j,height (length u))) = plane b c (base (child u j,0,0))"
  "altitude (base (u,j,height (length u))) = altitude (base (child u j,0,0))"
  by (simp_all add: base_position, simp add: child_def floor_step)

lemma edge_near:
  "e\<in>E \<Longrightarrow> near 2 (base (fst e)) (base (tip e))"
proof -
  assume e: "e\<in>E"
  obtain u j t a where e: "e=((u,j,t),a)" by (cases e) auto
  have h: "a \<Longrightarrow> t=0" using \<open>e\<in>E\<close> by (simp add: e)
  show ?thesis
  proof (cases a)
    case True then show ?thesis by (simp add: e h port_near)
  next
    case False show ?thesis
    proof (cases "Suc t=height (length u)")
      case False
      then show ?thesis using \<open>\<not>a\<close> by (simp add: e wire_near)
    next
      case True
      have "near 2 (base (u,j,t)) (base (child u j,0,0))"
        using wire_near[of u j t] by (simp only: near_def True at_join simp_thms)
      then show ?thesis by (simp add: e False True child_def)
    qed
  qed
qed

end
