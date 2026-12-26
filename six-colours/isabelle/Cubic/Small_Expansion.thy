theory Small_Expansion
  imports Iterated_Expansion
begin

section \<open>An invariant mean supplies finite sets of small expansion\<close>

lemma no_cone_doubling:
  fixes D :: "('x \<Rightarrow> 'x) set"
  assumes prob: "finite_mass Pfin mu"
    and f: "finite D" and k: "mu (cone K)=1"
    and g: "\<And>g. g\<in>D \<Longrightarrow> mass_perm mu g"
    and h: "\<And>W. W\<subseteq>cone K \<Longrightarrow> finite W \<Longrightarrow> 2*card W \<le> card (expands D W)"
  shows False
proof -
  interpret M: finite_mass Pfin mu by fact
  show False
  proof (rule M.no_doubling[OF finite_imageI[OF f, where h=image] cone_sub k])
    fix a and x::"'x set" assume a: "a\<in>image ` D" and x: "x\<in>Pfin"
    then show "a x\<in>Pfin" by auto
  next
    fix a and A::"'x set set" assume a: "a\<in>image ` D" and A: "A\<subseteq>Pfin"
    then obtain j where j: "j\<in>D" "a=image j" by auto
    show "mu (a ` A) = mu A" using g[OF j(1)] A unfolding j(2) mass_perm_def by blast
  next
    fix W assume w: "W\<subseteq>cone K" "finite W"
    show "2*card W \<le> card (reach (image ` D) W)" by (rule h[unfolded expands_def, OF w])
  qed
qed

theorem small_expansion:
  assumes f: "finite D" and k: "finite K" and r: "1<r"
    and g: "\<And>g. g\<in>D \<Longrightarrow> bij g" and mean: "extensive_mean D mu"
  obtains W where "W\<subseteq>cone K" "finite W" "real (card (expands (insert id D) W)) < r * real (card W)"
proof -
  let ?G = "insert id D"
  from mean have prob: "finite_mass Pfin mu" and full: "\<And>J. finite J \<Longrightarrow> mu (cone J)=1"
    and inv: "\<And>g A. g\<in>D \<Longrightarrow> A\<subseteq>Pfin \<Longrightarrow> mu (image g ` A) = mu A"
    unfolding extensive_mean_def by auto
  have g0: "mass_perm mu x" if x: "x\<in>?G" for x
    using x by (elim insertE) (simp add: mass_perm_id, unfold mass_perm_def, intro conjI allI impI inv g, assumption+)
  obtain n where n: "2<r^n" using real_arch_pow[OF r, where y=2] by auto
  have "\<exists>W. W\<subseteq>cone K \<and> finite W \<and> real (card (expands ?G W)) < r * real (card W)"
  proof (rule ccontr)
    assume no: "\<not>(\<exists>W. W\<subseteq>cone K \<and> finite W \<and> real (card (expands ?G W)) < r * real (card W))"
    have b: "r * real (card W) \<le> real (card (expands ?G W))" if "W\<subseteq>cone K" "finite W" for W
      using no that by (meson not_le)
    have p: "0\<le>r" using r by simp
    have fin: "finite ?G" using f by simp
    from amplify[where D="?G" and K=K and mu=mu and n=n and r=r, OF fin insertI1 _ k p _]
    obtain H J where H: "finite H" "\<forall>g\<in>H. mass_perm mu g" and J: "finite J"
      and pwr: "\<forall>W\<subseteq>cone J. finite W \<longrightarrow> r^n * real (card W) \<le> real (card (expands H W))"
      using b g0 by auto
    show False
    proof (rule no_cone_doubling[OF prob H(1) full[OF J]])
      show "g\<in>H \<Longrightarrow> mass_perm mu g" for g using H(2) by auto
    next
      fix W assume w: "W\<subseteq>cone J" "finite W"
      have "2 * real (card W) \<le> r^n * real (card W)" by (rule mult_right_mono[OF less_imp_le[OF n]]) simp
      also have "\<dots> \<le> real (card (expands H W))" using pwr w by blast
      finally show "2 * card W \<le> card (expands H W)" by linarith
    qed
  qed
  then show thesis using that by auto
qed

end
