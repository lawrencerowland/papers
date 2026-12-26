theory Extensive_Mean
  imports No_Doubling
begin

section \<open>Means on finite subsets\<close>

definition Pfin :: "'x set set" where "Pfin = {s. finite s}"

definition cone :: "'x set \<Rightarrow> 'x set set" where
  "cone K = {s. finite s \<and> K\<subseteq>s}"

lemma in_Pfin [simp]: "s\<in>Pfin \<longleftrightarrow> finite s" by (simp add: Pfin_def)
lemma in_cone [simp]: "s\<in>cone K \<longleftrightarrow> finite s \<and> K\<subseteq>s" by (simp add: cone_def)
lemma cone_sub: "cone K\<subseteq>Pfin" by auto

definition extensive_mean :: "('x \<Rightarrow> 'x) set \<Rightarrow> ('x set set \<Rightarrow> real) \<Rightarrow> bool" where
  "extensive_mean D mu \<longleftrightarrow> finite_mass Pfin mu \<and>
    (\<forall>K. finite K \<longrightarrow> mu (cone K)=1) \<and>
    (\<forall>g\<in>D. \<forall>A\<subseteq>Pfin. mu (image g ` A) = mu A)"

definition extensively_amenable where
  "extensively_amenable D \<longleftrightarrow> (\<exists>mu. extensive_mean D mu)"

definition expands :: "('x \<Rightarrow> 'x) set \<Rightarrow> 'x set set \<Rightarrow> 'x set set" where
  "expands D W = reach (image ` D) W"

lemma expands_iff:
  "s\<in>expands D W \<longleftrightarrow> (\<exists>g\<in>D. \<exists>t\<in>W. s=g ` t)"
  by (simp add: expands_def reach_iff)

lemma expands_finite: "finite D \<Longrightarrow> finite W \<Longrightarrow> finite (expands D W)"
  by (simp add: expands_def finite_reach)

lemma expands_Un: "expands (insert id D) W = W \<union> expands D W"
  by (auto simp: expands_iff)

lemma comp_image_finite:
  "finite D \<Longrightarrow> finite H \<Longrightarrow> finite {g \<circ> h |g h. g\<in>D \<and> h\<in>H}"
proof -
  assume a: "finite D" "finite H"
  have "{g \<circ> h |g h. g\<in>D \<and> h\<in>H} = (\<lambda>(g,h). g \<circ> h) ` (D\<times>H)"
    by (rule set_eqI) (auto simp: image_iff)
  then show ?thesis using a by auto
qed

lemma twice_expands:
  "expands D (expands H W) = expands {g \<circ> h |g h. g\<in>D \<and> h\<in>H} W"
proof (rule set_eqI, rule iffI)
  fix z assume x: "z\<in>expands D (expands H W)"
  from x[THEN expands_iff[THEN iffD1]] obtain g s where g: "g\<in>D" "s\<in>expands H W" "z=g ` s"
    by blast
  from g(2)[THEN expands_iff[THEN iffD1]] obtain h t where h: "h\<in>H" "t\<in>W" "s=h ` t"
    by blast
  have e: "g \<circ> h \<in> {g \<circ> h |g h. g\<in>D \<and> h\<in>H}"
    by (rule CollectI, rule exI[of _ g], rule exI[of _ h]) (simp add: g h)
  show "z\<in>expands {g \<circ> h |g h. g\<in>D \<and> h\<in>H} W"
    by (simp only: expands_iff, rule bexI[OF _ e], rule bexI[OF _ h(2)]) (simp add: g h image_image)
next
  fix z assume x: "z\<in>expands {g \<circ> h |g h. g\<in>D \<and> h\<in>H} W"
  then obtain f t where f: "f\<in>{g \<circ> h |g h. g\<in>D \<and> h\<in>H}" "t\<in>W" "z=f ` t"
    unfolding expands_iff by blast
  from f(1) obtain g h where a: "f=g \<circ> h" "g\<in>D" "h\<in>H" by auto
  show "z\<in>expands D (expands H W)"
    by (subst expands_iff, rule bexI[OF _ a(2)], rule bexI[where x="h ` t"])
       (simp add: f a image_image, subst expands_iff, rule bexI[OF _ a(3)], rule bexI[OF _ f(2)], simp)
qed

end
