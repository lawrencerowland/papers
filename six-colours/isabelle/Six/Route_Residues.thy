theory Route_Residues
  imports Route_Parallel
begin

section \<open>A finite partition by displacement and residue\<close>

definition route_tags :: "int \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> 'a \<Rightarrow> grid \<times> grid" where
  "route_tags R a b x = ((\<lambda>i. b x i-a x i), (\<lambda>i. a x i mod R))"

lemma route_tags_finite:
  assumes r: "0<R" and bd: "\<And>x i. x\<in>K \<Longrightarrow> abs (b x i - a x i) < R"
  shows "finite (route_tags R a b ` K)"
proof -
  let ?A = "PiE (UNIV::ax set) (\<lambda>_. {-R..R})"
  have f: "finite ?A" by (rule finite_PiE) auto
  have s: "route_tags R a b x \<in> ?A \<times> ?A" if x: "x\<in>K" for x
  proof -
    have a: "b x i - a x i \<in> {-R..R}" for i using bd[OF x, of i] by simp linarith
    have b: "a x i mod R \<in> {-R..R}" for i
      using r pos_mod_bound[OF r,of "a x i"] pos_mod_sign[OF r,of "a x i"] by simp
    show ?thesis unfolding route_tags_def by (rule SigmaI, rule PiE_I, rule a, simp, rule PiE_I, rule b, simp)
  qed
  show ?thesis by (rule finite_subset[OF _ finite_cartesian_product[OF f f]]) (rule image_subsetI, rule s, assumption)
qed

lemma route_residue_gap:
  assumes r: "0<R" and h: "x mod R=y mod R" and ne: "x\<noteq>y"
  shows "R \<le> abs ((x::int)-y)"
proof -
  have d: "R dvd x-y" using h by (simp only: mod_eq_dvd_iff)
  have "abs R \<le> abs (x-y)" by (rule dvd_imp_le_int[OF _ d]) (simp add: ne)
  then show ?thesis using r by simp
qed

theorem bounded_pairs:
  assumes r: "0<R" and bd: "\<And>x i. x\<in>K \<Longrightarrow> abs (b x i-a x i)<R"
    and a: "inj_on a K" and b: "inj_on b K"
    and d: "a ` K \<inter> b ` K={}" and ok: "a ` K\<subseteq>oct" "b ` K\<subseteq>oct"
  shows "routable_pairs K a b"
proof -
  let ?f = "route_tags R a b"
  have fin: "finite (?f ` K)" by (rule route_tags_finite[OF r]) (rule bd, assumption)
  show ?thesis
  proof (rule pairs_partition[OF a b d fin])
    fix c assume c: "c\<in>?f ` K"
    let ?U = "{x\<in>K. ?f x=c}"
    have t: "a x i mod R=snd c i" "b x i-a x i=fst c i" if "x\<in>?U" for x i
      using that by (auto simp: route_tags_def)
    have cl: "route_clear ?U a R"
    proof (unfold route_clear_def, intro ballI impI)
      fix x y assume x: "x\<in>?U" and y: "y\<in>?U" and h: "x\<noteq>y"
      have "a x\<noteq>a y" using a x y h unfolding inj_on_def by blast
      then obtain i where u: "a x i\<noteq>a y i" by (auto simp: fun_eq_iff)
      show "\<exists>i. R \<le> abs (a x i-a y i)"
        by (rule exI[of _ i], rule route_residue_gap[OF r _ u]) (simp only: t(1)[OF x] t(1)[OF y])
    qed
    have eq: "route_delta ?U a b (fst c)"
      unfolding route_delta_def by (intro ballI allI, rule t(2), assumption)
    obtain x where x: "x\<in>K" "?f x=c" using c by auto
    have v: "x\<in>?U" using x by simp
    have l: "abs (fst c i)<R" for i using bd[OF x(1), of i] by (simp only: t(2)[OF v])
    show "routable_pairs ?U a b" by (rule route_parallel[OF cl eq _ ], rule l)
      (use ok in \<open>auto simp: image_subset_iff\<close>)
  qed
qed

end
