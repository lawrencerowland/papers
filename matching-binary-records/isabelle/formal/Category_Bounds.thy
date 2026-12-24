theory Category_Bounds
  imports Complex_Main
begin

section \<open>Upper bounds outside a negligible set\<close>

locale category_bounds =
  fixes tiny :: "'g set \<Rightarrow> bool"
  assumes empty_tiny: "tiny {}"
    and whole: "\<not>tiny UNIV"
    and down: "\<And>A B. A \<subseteq> B \<Longrightarrow> tiny B \<Longrightarrow> tiny A"
    and join: "\<And>A B. tiny A \<Longrightarrow> tiny B \<Longrightarrow> tiny (A \<union> B)"
    and sequence: "\<And>F::nat \<Rightarrow> 'g set. (\<And>n. tiny (F n)) \<Longrightarrow> tiny (\<Union>n. F n)"
begin

definition upper :: "('g \<Rightarrow> real) \<Rightarrow> real set" where
  "upper f = {u. tiny {h. f h > u}}"

definition peak :: "('g \<Rightarrow> real) \<Rightarrow> real" where
  "peak f = Inf (upper f)"

lemma upperI:
  assumes "\<And>h. f h \<le> u"
  shows "u \<in> upper f"
proof -
  have "{h. f h > u} = {}" by (simp add: not_less[THEN iffD2, OF assms])
  thus ?thesis by (simp add: upper_def empty_tiny)
qed

lemma upper_floor:
  assumes low: "\<And>h. b \<le> f h" and v: "v \<in> upper f"
  shows "b\<le>v"
proof (rule ccontr)
  assume "\<not> b\<le>v"
  have "{h. f h > v} = UNIV" using less_le_trans[OF not_le[THEN iffD1, OF \<open>\<not> b\<le>v\<close>] low] by simp
  with v show False by (simp add: upper_def whole)
qed

lemma peak_le:
  assumes low: "\<And>h. b \<le> f h" and v: "v \<in> upper f"
  shows "peak f \<le> v"
  unfolding peak_def by (rule cInf_lower[OF v], rule bdd_belowI, rule upper_floor[OF low], assumption)

lemma peak_ge:
  assumes high: "\<And>h. f h \<le> B"
    and low: "\<And>r. r<b \<Longrightarrow> \<not>tiny {h. f h > r}"
  shows "b \<le> peak f"
proof -
  have "B \<in> upper f" by (rule upperI[where f=f, OF high])
  moreover have "\<And>u. u \<in> upper f \<Longrightarrow> b\<le>u"
    using low unfolding upper_def by (auto intro: ccontr)
  ultimately show ?thesis unfolding peak_def by (intro cInf_greatest) auto
qed

lemma peak_upper:
  assumes low: "\<And>h. b \<le> f h" and high: "\<And>h. f h \<le> B"
  shows "peak f \<in> upper f"
proof -
  have nz: "upper f \<noteq> {}" using upperI[where f=f, OF high] by auto
  have sm: "tiny {h. f h > peak f + 1 / real (Suc n)}" for n
  proof -
    have lt: "Inf (upper f) < peak f + 1 / real (Suc n)" by (simp add: peak_def)
    obtain v where v: "v \<in> upper f" "v < peak f + 1 / real (Suc n)"
      using cInf_lessD[OF nz lt] by blast
    show ?thesis by (rule down[where B="{h. f h > v}"]) (use v in \<open>auto simp: upper_def\<close>)
  qed
  have sub: "{h. f h > peak f} \<subseteq> (\<Union>n. {h. f h > peak f + 1 / real (Suc n)})"
  proof
    fix h
    assume h: "h \<in> {h. f h > peak f}"
    then have "0 < f h - peak f" by simp
    from reals_Archimedean[OF this] obtain n where "1 / real (Suc n) < f h - peak f" unfolding inverse_eq_divide by blast
    then show "h \<in> (\<Union>n. {h. f h > peak f + 1 / real (Suc n)})"
      by (intro UN_I[where a=n]) (simp_all add: less_diff_eq add.commute)
  qed
  show ?thesis unfolding upper_def by (rule CollectI, rule down[OF sub sequence[OF sm]])
qed

lemma peak_compare:
  assumes lo: "\<And>h. l \<le> f h" and gl: "\<And>h. b \<le> g h" and gu: "\<And>h. g h \<le> B"
    and c: "\<And>h. f h \<le> g h + d"
  shows "peak f \<le> peak g + d"
proof -
  have v: "peak g \<in> upper g" by (rule peak_upper[OF gl gu])
  have sub: "{h. peak g + d < f h} \<subseteq> {h. peak g < g h}"
  proof
    fix h assume "h \<in> {h. peak g + d < f h}"
    then show "h \<in> {h. peak g < g h}" using c[of h] unfolding mem_Collect_eq by linarith
  qed
  show ?thesis by (rule peak_le[OF lo], unfold upper_def, rule CollectI, rule down[OF sub])
    (use v in \<open>simp add: upper_def\<close>)
qed

lemma peak_translate:
  assumes inv: "\<And>A. tiny (t -` A) = tiny A"
  shows "peak (\<lambda>h. f (t h)) = peak f"
proof -
  have su: "{h. f (t h) > u} = t -` {h. f h > u}" for u by auto
  show ?thesis by (simp only: peak_def upper_def su inv)
qed

lemma thick_diff:
  assumes big: "\<not>tiny A" and sm: "tiny B" and sub: "A \<subseteq> B \<union> C"
  shows "\<not>tiny C"
  using big down[OF sub] join[OF sm] by blast

end
end

