theory Piecewise_Mass
  imports Finite_Neighbours
begin

section \<open>What a finitely additive probability rules out\<close>

locale finite_mass =
  fixes Y :: "'s set" and mu :: "'s set \<Rightarrow> real"
  assumes one: "mu Y=1"
    and positive: "\<And>B. B\<subseteq>Y \<Longrightarrow> 0\<le>mu B"
    and add: "\<And>B C. B\<subseteq>Y \<Longrightarrow> C\<subseteq>Y \<Longrightarrow> B\<inter>C={} \<Longrightarrow> mu (B\<union>C)=mu B+mu C"
begin

lemma empty_mass [simp]: "mu {}=0" using add[of "{}" "{}"] by simp

lemma monotone_mass:
  assumes a: "A\<subseteq>B" and b: "B\<subseteq>Y"
  shows "mu A \<le> mu B"
proof -
  have x: "B-A\<subseteq>Y" using b by auto
  have eq: "B = A\<union>(B-A)" using a by auto
  have "mu B = mu A + mu (B-A)" by (subst (1) eq, rule add[OF subset_trans[OF a b] x]) auto
  then show ?thesis using positive[OF x] by linarith
qed

lemma finite_union_mass:
  assumes f: "finite D" and y: "\<And>i. i\<in>D \<Longrightarrow> B i \<subseteq> Y"
    and d: "\<And>i j. i\<in>D \<Longrightarrow> j\<in>D \<Longrightarrow> i\<noteq>j \<Longrightarrow> B i\<inter>B j={}"
  shows "mu (\<Union>i\<in>D. B i) = (\<Sum>i\<in>D. mu (B i))"
  using f y d
proof (induction D rule: finite_induct)
  case empty then show ?case by simp
next
  case (insert i D)
  have a: "B i \<subseteq> Y" using insert.prems(1) by simp
  have b: "(\<Union>j\<in>D. B j)\<subseteq>Y" using insert.prems(1) by auto
  have dis: "B i \<inter> (\<Union>j\<in>D. B j) = {}" using insert.prems(2) insert.hyps(2) by blast
  have "mu (\<Union>j\<in>D. B j) = (\<Sum>j\<in>D. mu (B j))" by (rule insert.IH) (use insert.prems in auto)
  then show ?case using insert.hyps add[OF a b dis] by simp
qed

lemma piecewise_mass:
  fixes D :: "('s\<Rightarrow>'s) set"
  assumes finite: "finite D" and a: "A\<subseteq>Y" and maps: "\<And>g x. g\<in>D \<Longrightarrow> x\<in>Y \<Longrightarrow> g x\<in>Y"
    and inv: "\<And>g B. g\<in>D \<Longrightarrow> B\<subseteq>Y \<Longrightarrow> mu (g ` B) = mu B"
    and inj: "inj_on h A" and pieces: "\<And>x. x\<in>A \<Longrightarrow> \<exists>g\<in>D. h x=g x"
  shows "mu (h ` A) = mu A"
proof -
  obtain f where fg: "\<And>x. x\<in>A \<Longrightarrow> f x\<in>D \<and> h x=f x x"
    using bchoice[of A "\<lambda>x g. g\<in>D \<and> h x=g x"] pieces by blast
  let ?U = "\<lambda>g. {x\<in>A. f x=g}"
  have all: "A=(\<Union>g\<in>D. ?U g)" using fg by auto
  have u: "?U g \<subseteq> Y" for g using a by auto
  have p: "h ` ?U g = g ` ?U g" for g by (rule image_cong[OF refl]) (use fg in auto)
  have dis: "h ` ?U i \<inter> h ` ?U j = {}" if "i\<noteq>j" for i j
    using inj that by (auto simp: inj_on_def)
  have y: "h ` ?U i \<subseteq> Y" if i: "i\<in>D" for i
    by (simp only: p) (use maps[OF i] u[of i] in auto)
  have "h ` A = (\<Union>g\<in>D. h ` ?U g)" by (subst all, rule image_UN)
  then have "mu (h ` A) = mu (\<Union>g\<in>D. h ` ?U g)" by (rule arg_cong)
  also have "\<dots> = (\<Sum>g\<in>D. mu (h ` ?U g))" by (rule finite_union_mass[OF finite], rule y, assumption, rule dis, assumption)
  also have "\<dots> = (\<Sum>g\<in>D. mu (?U g))" by (rule sum.cong[OF refl]) (simp only: p inv u)
  also have "\<dots> = mu (\<Union>g\<in>D. ?U g)" by (rule finite_union_mass[OF finite, symmetric]) (use u in auto)
  also have "\<dots> = mu A" by (rule arg_cong[OF all[symmetric]])
  finally show ?thesis .
qed

end

end
