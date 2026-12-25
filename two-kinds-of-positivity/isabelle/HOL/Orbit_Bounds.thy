theory Orbit_Bounds
  imports Support_Refinement "HOL-Library.FuncSet"
begin

section \<open>A finite projection bounds the number of distinct names, and of values\<close>

lemma factor_image:
  assumes fs: "finite S" and bound: "\<And>i. i\<in>S \<Longrightarrow> finite (D i)"
    and fits: "\<And>g i. g\<in>H \<Longrightarrow> i\<in>S \<Longrightarrow> q g i\<in>D i"
    and same: "\<And>g h. g\<in>H \<Longrightarrow> h\<in>H \<Longrightarrow> (\<And>i. i\<in>S \<Longrightarrow> q g i=q h i) \<Longrightarrow> f g=f h"
  shows "finite (f ` H) \<and> card (f ` H) \<le> (\<Prod>i\<in>S. card (D i))"
proof -
  let ?r = "\<lambda>g. restrict (q g) S"
  let ?T = "Pi\<^sub>E S D"
  have ft: "finite ?T" by (rule finite_PiE[OF fs bound])
  have into: "\<And>g. g\<in>H \<Longrightarrow> ?r g\<in>?T" by (simp only: restrict_PiE_iff, blast intro: fits)
  have ok: "\<forall>x y. x\<in>H \<and> y\<in>H \<and> ?r x = ?r y \<longrightarrow> f x = f y"
  proof (intro allI impI)
    fix x y assume xy: "x\<in>H \<and> y\<in>H \<and> ?r x = ?r y"
    show "f x=f y"
    proof (rule same[OF xy[THEN conjunct1] xy[THEN conjunct2, THEN conjunct1]])
      fix i assume i: "i\<in>S"
      show "q x i = q y i" using fun_cong[OF xy[THEN conjunct2, THEN conjunct2], of i] by (simp add: i)
    qed
  qed
  then obtain h where h: "\<forall>g. g\<in>H \<longrightarrow> f g=h (?r g)"
    using function_factors_left_gen[where P="\<lambda>x. x\<in>H" and g="?r" and f=f] by blast
  have sub: "f ` H \<subseteq> h ` ?T" using into h by blast
  have out: "finite (h ` ?T)" using ft by simp
  have "card (f ` H) \<le> card ?T" by (rule order_trans[OF card_mono[OF out sub] card_image_le[OF ft]])
  then show ?thesis using finite_subset[OF sub out] by (simp add: card_PiE[OF fs])
qed

locale motion_action =
  fixes H :: "'g::group_add set" and q :: "'g \<Rightarrow> nat \<Rightarrow> 'a" and identity :: "nat \<Rightarrow> 'a"
    and act :: "'g \<Rightarrow> 'x \<Rightarrow> 'x"
  assumes zero: "0\<in>H" and plus: "\<And>g h. g\<in>H \<Longrightarrow> h\<in>H \<Longrightarrow> g+h\<in>H" and inv: "\<And>g. g\<in>H \<Longrightarrow> -g\<in>H"
    and delta: "\<And>g h i. g\<in>H \<Longrightarrow> h\<in>H \<Longrightarrow> q g i=q h i \<Longrightarrow> q (-g+h) i=identity i"
    and un: "\<And>x. act 0 x=x" and law: "\<And>g h x. g\<in>H \<Longrightarrow> h\<in>H \<Longrightarrow> act g (act h x) = act (g+h) x"
begin

lemma fixed_tail:
  assumes g: "g\<in>H" and h: "h\<in>H"
    and held: "\<And>u. u\<in>H \<Longrightarrow> (\<And>i. i\<in>J \<Longrightarrow> q u i=identity i) \<Longrightarrow> act u x=x"
    and agree: "\<And>i. i\<in>J \<Longrightarrow> q g i=q h i"
  shows "act g x = act h x"
proof -
  have t: "-g+h\<in>H" by (rule plus[OF inv[OF g] h])
  have s: "act (-g+h) x=x" by (rule held[OF t]) (auto intro: delta[OF g h] agree)
  have "act g (act (-g+h) x) = act h x" by (simp only: law[OF g t] add_minus_cancel)
  then show ?thesis by (simp only: s)
qed

theorem small_orbit:
  fixes readout :: "'x \<Rightarrow> 'y"
  assumes sub: "U\<subseteq>H" and finite: "finite S" and sizes: "\<And>i. i\<in>S \<Longrightarrow> finite (D i)"
    and typeq: "\<And>g i. g\<in>U \<Longrightarrow> i\<in>S \<Longrightarrow> q g i\<in>D i"
    and held: "\<And>u. u\<in>H \<Longrightarrow> (\<And>i. i\<in>J \<Longrightarrow> q u i=identity i) \<Longrightarrow> act u x=x"
    and omit: "\<And>g i. g\<in>U \<Longrightarrow> i\<in>J-S \<Longrightarrow> q g i=identity i"
  shows "finite ((\<lambda>u. readout (act u x)) ` U) \<and>
       card ((\<lambda>u. readout (act u x)) ` U) \<le> (\<Prod>i\<in>S. card (D i))"
proof (rule factor_image[where q=q, OF finite sizes typeq])
  fix g h assume g: "g\<in>U" and h: "h\<in>U" and s: "\<And>i. i\<in>S \<Longrightarrow> q g i=q h i"
  have eq: "\<And>i. i\<in>J \<Longrightarrow> q g i=q h i"
  proof -
    fix i assume i: "i\<in>J"
    show "q g i=q h i" by (cases "i\<in>S") (simp add: s, simp add: omit g h i)
  qed
  show "readout (act g x)=readout (act h x)"
    by (rule arg_cong[where f=readout], rule fixed_tail[where J=J, OF subsetD[OF sub g] subsetD[OF sub h] held eq])
qed

lemma orbit_stable:
  assumes g: "g\<in>H"
  shows "act g ` ((\<lambda>u. act u x) ` H) = (\<lambda>u. act u x) ` H"
proof
  show "act g ` ((\<lambda>u. act u x) ` H) \<subseteq> (\<lambda>u. act u x) ` H"
  proof (rule subsetI, elim imageE)
    fix t y h assume a: "t=act g y" "y=act h x" "h\<in>H"
    have "t=act (g+h) x" using a law[OF g a(3)] by simp
    then show "t\<in>(\<lambda>u. act u x) ` H" using plus[OF g a(3)] by blast
  qed
  show "(\<lambda>u. act u x) ` H \<subseteq> act g ` ((\<lambda>u. act u x) ` H)"
  proof (rule subsetI, elim imageE)
    fix y h assume a: "y=act h x" "h\<in>H"
    have d: "-g+h\<in>H" by (rule plus[OF inv[OF g] a(2)])
    have eq: "y=act g (act (-g+h) x)" by (simp only: law[OF g d] add_minus_cancel a)
    show "y\<in>act g ` ((\<lambda>u. act u x) ` H)" by (rule image_eqI[where x="act (-g+h) x"], rule eq, rule imageI, rule d)
  qed
qed

text \<open>A stabiliser of the index which fixes the chosen vector produces
  just one vector at each index in the translated orbit.\<close>

theorem unique_transport:
  fixes idx :: "'g \<Rightarrow> 'i \<Rightarrow> 'i"
  assumes idx_law: "\<And>g h i. g\<in>H \<Longrightarrow> h\<in>H \<Longrightarrow> idx g (idx h i) = idx (g+h) i"
    and idx_id: "\<And>i. idx 0 i=i"
    and held: "\<And>u. u\<in>H \<Longrightarrow> idx u i=i \<Longrightarrow> act u x=x"
    and g: "g\<in>H" and h: "h\<in>H" and same: "idx g i=idx h i"
  shows "act g x = act h x"
proof -
  have d: "-g+h\<in>H" by (rule plus[OF inv[OF g] h])
  have "idx (-g+h) i=idx (-g) (idx h i)" by (simp only: idx_law[OF inv[OF g] h])
  also have "\<dots> = idx (-g) (idx g i)" using same by simp
  also have "\<dots> = i" by (simp add: idx_law[OF inv[OF g] g] idx_id)
  finally have kept: "act (-g+h) x=x" by (rule held[OF d])
  have "act g (act (-g+h) x) = act h x"
    by (simp only: law[OF g d] add_minus_cancel)
  then show ?thesis by (simp only: kept)
qed

end
end
