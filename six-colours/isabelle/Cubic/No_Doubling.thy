theory No_Doubling
  imports Piecewise_Mass
begin

section \<open>Expansion by a factor of two is impossible on a set of full mass\<close>

definition reach :: "('s \<Rightarrow> 's) set \<Rightarrow> 's set \<Rightarrow> 's set" where
  "reach D A = (\<Union>g\<in>D. g ` A)"

lemma reach_iff: "y\<in>reach D A \<longleftrightarrow> (\<exists>g\<in>D. \<exists>x\<in>A. y=g x)"
  by (simp add: reach_def image_iff)

lemma finite_reach: "finite D \<Longrightarrow> finite A \<Longrightarrow> finite (reach D A)"
  by (simp add: reach_def)

lemma doubling_matching:
  assumes fin: "finite D"
    and grows: "\<And>U. U\<subseteq>A \<Longrightarrow> finite U \<Longrightarrow> 2 * card U \<le> card (reach D U)"
  obtains h where "inj_on h (A \<times> (UNIV::bool set))"
    "\<And>x b. x\<in>A \<Longrightarrow> \<exists>g\<in>D. h (x,b) = g x"
proof -
  let ?C = "A \<times> (UNIV::bool set)"
  let ?f = "\<lambda>p. (\<lambda>g. g (fst p)) ` D"
  have hall: "satisfies_hall ?C ?f"
  proof (unfold satisfies_hall_def, intro allI impI)
    fix V assume a: "V\<subseteq>?C" and v: "finite V"
    let ?U = "fst ` V"
    have u: "finite ?U" using v by auto
    have sub: "?U\<subseteq>A" using a by auto
    have set: "reach D ?U = options_for ?f V"
      by (rule set_eqI, simp only: reach_iff options_iff image_iff) blast
    have "card V \<le> card (?U \<times> (UNIV::bool set))" by (rule card_mono, simp add: u, rule subsetI, subst prod.collapse[symmetric], rule SigmaI, rule imageI) simp_all
    also have "\<dots> = 2 * card ?U" by (simp add: card_cartesian_product mult.commute)
    also have "\<dots> \<le> card (reach D ?U)" by (rule grows[OF sub u])
    finally show "card V \<le> card (options_for ?f V)" by (simp only: set)
  qed
  interpret M: finite_options ?C ?f
    by (rule finite_options.intro) (simp_all add: fin hall)
  obtain h where h: "inj_on h ?C" and act: "\<And>p. p\<in>?C \<Longrightarrow> h p\<in>?f p"
    by (rule M.full_matching) (rule that, assumption+)
  show thesis
  proof (rule that[OF h])
    fix x b assume x: "x\<in>A"
    have "h (x,b) \<in> (\<lambda>g. g (fst (x,b))) ` D" by (rule act) (simp add: x)
    then show "\<exists>g\<in>D. h (x,b)=g x" by (simp add: image_iff)
  qed
qed

context finite_mass
begin

lemma no_doubling:
  assumes finite: "finite D" and a: "A\<subseteq>Y" and entire: "mu A=1"
    and maps: "\<And>g x. g\<in>D \<Longrightarrow> x\<in>Y \<Longrightarrow> g x\<in>Y"
    and inv: "\<And>g B. g\<in>D \<Longrightarrow> B\<subseteq>Y \<Longrightarrow> mu (g ` B)=mu B"
    and grows: "\<And>U. U\<subseteq>A \<Longrightarrow> finite U \<Longrightarrow> 2*card U \<le> card (reach D U)"
  shows False
proof -
  obtain h where inj: "inj_on h (A \<times> (UNIV::bool set))" and act: "\<And>x b. x\<in>A \<Longrightarrow> \<exists>g\<in>D. h (x,b)=g x"
    by (rule doubling_matching[where A=A, OF finite], rule grows, assumption+) (rule that, assumption+)
  let ?X = "\<lambda>b. (\<lambda>x. h (x,b)) ` A"
  have sub: "?X b \<subseteq> Y" for b
  proof (rule image_subsetI)
    fix x assume x: "x\<in>A"
    obtain g where g: "g\<in>D" "h (x,b)=g x" using act[OF x, of b] by auto
    show "h (x,b)\<in>Y" by (simp only: g(2), rule maps[OF g(1)], rule subsetD[OF a x])
  qed
  have dis: "?X False \<inter> ?X True = {}"
  proof (rule equals0I)
    fix y assume "y \<in> ?X False \<inter> ?X True"
    then obtain u v where h: "u\<in>A" "v\<in>A" "h (u,False)=h (v,True)" by auto
    have "(u,False)=(v,True)" by (rule inj_onD[OF inj h(3)]) (simp_all add: h(1,2))
    then show False by simp
  qed
  have piece: "mu (?X b) = 1" for b
  proof -
    have ij: "inj_on (\<lambda>x. h (x,b)) A"
    proof (rule inj_onI)
      fix x y assume x: "x\<in>A" "y\<in>A" "h (x,b)=h (y,b)"
      have "(x,b)=(y,b)" by (rule inj_onD[OF inj x(3)]) (simp_all add: x)
      then show "x=y" by simp
    qed
    have "mu (?X b) = mu A"
      by (rule piecewise_mass[OF finite a _ _ ij], rule maps, assumption+, rule inv, assumption+) (rule act, assumption)
    then show ?thesis by (simp add: entire)
  qed
  have "mu (?X False \<union> ?X True) = 1+1" by (simp only: add[OF sub sub dis] piece)
  also have "mu (?X False \<union> ?X True) \<le> mu Y"
    by (rule monotone_mass) (simp_all add: sub)
  ultimately show False by (simp add: one)
qed

end

end
