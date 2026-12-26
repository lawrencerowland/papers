theory Route_Words
  imports Six_Base
begin

section \<open>Finite expressions in octant matchings\<close>

definition routed :: "gm \<Rightarrow> bool" where
  "routed g \<longleftrightarrow> (\<exists>L. family L \<and> g\<in>word_group (hops L))"

lemma route_family_Un: "family L \<Longrightarrow> family J \<Longrightarrow> family (L\<union>J)"
  by (auto simp: family_def)

lemma route_mono:
  "L\<subseteq>J \<Longrightarrow> word_group (hops L) \<subseteq> word_group (hops J)"
proof -
  assume a: "L\<subseteq>J"
  have s: "hops L \<subseteq> hops J" by (simp only: hops_def image_mono[OF a])
  show ?thesis
  proof
    fix g assume g: "g\<in>word_group (hops L)"
    then obtain w where w: "set w\<subseteq>hops L" "g=fold id w" unfolding word_group_def by auto
    show "g\<in>word_group (hops J)" by (subst w(2), rule word_in, rule subset_trans[OF w(1) s])
  qed
qed

lemma routed_id: "routed id"
  by (simp only: routed_def, rule exI[of _ "{}"]) (simp add: family_def)

lemma routed_flip:
  assumes "spaced i U" "U\<subseteq>oct"
  shows "routed (flip_edges i U)"
  unfolding routed_def
  by (rule exI[of _ "{(i,U)}"], intro conjI word_single) (simp_all add: family_def hops_def assms)

lemma routed_comp:
  assumes "routed g" "routed f"
  shows "routed (g \<circ> f)"
proof -
  obtain L where g: "family L" "g\<in>word_group (hops L)" using assms(1) unfolding routed_def by auto
  obtain J where f: "family J" "f\<in>word_group (hops J)" using assms(2) unfolding routed_def by auto
  show ?thesis unfolding routed_def
    by (rule exI[of _ "L\<union>J"], rule conjI[OF route_family_Un[OF g(1) f(1)]], rule comp_words)
       (rule subsetD[OF route_mono g(2)], simp, rule subsetD[OF route_mono f(2)], simp)
qed

lemma routed_finite:
  assumes "finite G" "\<And>g. g\<in>G \<Longrightarrow> routed g"
  shows "\<exists>L. family L \<and> G\<subseteq>word_group (hops L)"
  using assms
proof (induction G rule: finite_induct)
  case empty
  show ?case by (rule exI[of _ "{}"]) (simp add: family_def)
next
  case (insert g G)
  have a: "\<exists>L. family L \<and> G\<subseteq>word_group (hops L)" by (rule insert.IH) (auto intro: insert.prems)
  obtain L where l: "family L" "G\<subseteq>word_group (hops L)" using a by auto
  have "routed g" by (rule insert.prems) simp
  then obtain J where j: "family J" "g\<in>word_group (hops J)" unfolding routed_def by auto
  show ?case by (rule exI[of _ "L\<union>J"], rule conjI[OF route_family_Un[OF l(1) j(1)]],
      rule insert_subsetI, rule subsetD[OF route_mono j(2)], simp,
      rule subset_trans[OF l(2) route_mono], simp)
qed

lemma route_word_mean:
  assumes m: "extensive_mean D mu"
    and g: "g\<in>word_group D" and a: "A\<subseteq>Pfin"
  shows "mu (image g ` A)=mu A"
proof -
  obtain w where w: "set w\<subseteq>D" "g=fold id w" using g unfolding word_group_def by auto
  have inv: "mu (image h ` B)=mu B" if "h\<in>D" "B\<subseteq>Pfin" for h B
    using m that unfolding extensive_mean_def by auto
  show ?thesis unfolding w(2) using w(1) a
  proof (induction w arbitrary: A)
    case Nil then show ?case by simp
  next
    case (Cons h v)
    have b: "image h ` A \<subseteq> Pfin" using Cons.prems(2) by auto
    have s: "set v \<subseteq> D" "h\<in>D" using Cons.prems(1) by auto
    have e: "image (fold id (h#v)) ` A = image (fold id v) ` (image h ` A)"
      by (simp add: image_image)
    show ?case by (simp only: e Cons.IH[OF s(1) b] inv[OF s(2) Cons.prems(2)] )
  qed
qed

lemma route_word_action:
  assumes e: "extensively_amenable D" and g: "G\<subseteq>word_group D"
  shows "extensively_amenable G"
proof -
  obtain mu where m: "extensive_mean D mu" using e unfolding extensively_amenable_def by auto
  show ?thesis unfolding extensively_amenable_def extensive_mean_def
    by (rule exI[of _ mu], rule conjI[OF conjunct1[OF m[unfolded extensive_mean_def]]],
      rule conjI[OF conjunct1[OF conjunct2[OF m[unfolded extensive_mean_def]]]],
      intro ballI allI impI, rule route_word_mean[OF m], rule subsetD[OF g], assumption+)
qed

end
