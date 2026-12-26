theory Finite_Obstruction
  imports Geometric_Budget
begin

section \<open>The finite probability test\<close>

definition allows_samples :: "('x \<Rightarrow> 'x) set \<Rightarrow> bool" where
  "allows_samples D \<longleftrightarrow> (\<forall>K. finite K \<longrightarrow> (\<forall>e>0. \<exists>W p.
     sample W p \<and> (\<forall>s\<in>W. finite s \<and> K\<subseteq>s) \<and>
     (\<forall>g\<in>D. \<forall>V. finite V \<longrightarrow> (\<Sum>s\<in>V. abs (p s - p (g ` s))) \<le> e)))"

definition images :: "('i \<Rightarrow> 'l \<Rightarrow> 'x \<Rightarrow> 'x) \<Rightarrow> 'i \<Rightarrow> 'x set \<Rightarrow> 'l \<Rightarrow> 'x set" where
  "images G i s a = G i a ` s"

definition moves :: "('i \<Rightarrow> 'l \<Rightarrow> 'x \<Rightarrow> 'x) \<Rightarrow> ('x \<Rightarrow> 'x) set" where
  "moves G = {G i a |i a. True}"

lemma moves_finite: "finite (moves (G :: 'i::finite \<Rightarrow> 'l::finite \<Rightarrow> 'x \<Rightarrow> 'x))"
proof -
  have "moves G = (\<lambda>(i,a). G i a) ` UNIV" by (auto simp: moves_def image_iff)
  then show ?thesis by simp
qed

lemma sample_witness:
  assumes ea: "allows_samples D" and k: "finite K" and e: "0<e"
  obtains W p where "sample W p" "\<And>s. s\<in>W \<Longrightarrow> finite s \<and> K\<subseteq>s"
    "\<And>g V. g\<in>D \<Longrightarrow> finite V \<Longrightarrow> (\<Sum>s\<in>V. abs (p s - p (g ` s))) \<le> e"
proof -
  note ok = ea[unfolded allows_samples_def, THEN spec, THEN mp, OF k, THEN spec, THEN mp, OF e]
  from ok obtain W p where a: "sample W p" "\<forall>s\<in>W. finite s \<and> K\<subseteq>s"
      "\<forall>g\<in>D. \<forall>V. finite V \<longrightarrow> (\<Sum>s\<in>V. abs (p s - p (g ` s))) \<le> e" by clarify
  show thesis by (rule that[OF a(1)]) (use a(2,3) in auto)
qed

lemma samples_mono:
  fixes D :: "('x \<Rightarrow> 'x) set"
  assumes ea: "allows_samples D" and sub: "D'\<subseteq>D"
  shows "allows_samples D'"
  unfolding allows_samples_def
proof (intro allI impI)
  fix K::"'x set" and e::real
  assume k: "finite K" and e: "0 < e"
  show "\<exists>W p. sample W p \<and> (\<forall>s\<in>W. finite s \<and> K\<subseteq>s) \<and>
     (\<forall>g\<in>D'. \<forall>V. finite V \<longrightarrow> (\<Sum>s\<in>V. abs (p s - p (g ` s))) \<le> e)"
  proof (rule sample_witness[OF ea k e])
    fix W::"'x set set" and p::"'x set \<Rightarrow> real"
    assume s: "sample W p" and a: "\<And>s. s\<in>W \<Longrightarrow> finite s \<and> K\<subseteq>s"
      and h: "\<And>g V. g\<in>D \<Longrightarrow> finite V \<Longrightarrow> (\<Sum>s\<in>V. abs (p s - p (g ` s))) \<le> e"
    show ?thesis by (intro exI[of _ W] exI[of _ p] conjI s ballI allI impI h a) (use sub in auto)
  qed
qed

lemma images_instructions:
  assumes i: "instructions (\<lambda>x a. G j a x) q rv hold"
  shows "instructions (images G j) q rv hold"
proof -
  interpret I: instructions "\<lambda>x a. G j a x" q rv hold by (rule i)
  show ?thesis
    by unfold_locales (auto simp: images_def I.invol I.qsym I.rest I.self I.lazy I.q_nn I.q_one
      image_image I.undo, insert I.lazy, linarith)
qed

text \<open>A price for each prefix is computed from the same starting set. Its
  expectation under fresh instructions must be small when one path is read
  from a fixed endpoint.\<close>

theorem obstruction:
  fixes G :: "'i::finite \<Rightarrow> 'l::finite \<Rightarrow> 'x \<Rightarrow> 'x"
    and F :: "nat \<Rightarrow> 'i \<Rightarrow> 'x set \<Rightarrow> ('i \<Rightarrow> 'l) list \<Rightarrow> real"
  assumes instr: "\<And>i. instructions (\<lambda>x a. G i a x) q rv hold"
    and rate: "0\<le>r" "r<1"
    and ref: "\<And>n i. N0 \<le> n \<Longrightarrow> reference_bound (images G) q i (Suc n) (F n i) (C*r^n)"
    and anchor: "\<And>N. finite (K N)"
    and cover: "\<And>N W. N0 \<le> N \<Longrightarrow> finite W \<Longrightarrow> (\<And>s. s\<in>W \<Longrightarrow> finite s \<and> K N \<subseteq> s) \<Longrightarrow>
      \<exists>H. \<forall>s\<in>W. \<forall>w. length w=H \<longrightarrow>
        1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. F n i s (take (Suc n) w))"
  shows "\<not> allows_samples (moves G)"
proof
  assume ea: "allows_samples (moves G)"
  let ?c = "card (UNIV::'i set)"
  obtain d e N where d: "0<d" and e: "0<e" and N: "N0 \<le> N" and cost:
    "\<And>H. real ?c * (e/d) + (\<Sum>n\<in>{N..<H}. real ?c * ((exp (2*d)^ ?c)^Suc n * (C*r^n))) < 1"
    by (rule geometric_budget[where firstN=N0 and c="?c" and C=C, OF rate finite_UNIV_card_ge_0[OF finite]]) (rule that, assumption+)
  obtain W p where P: "sample W p" and ok: "\<And>s. s\<in>W \<Longrightarrow> finite s \<and> K N\<subseteq>s"
     and test: "\<And>g V. g\<in>moves G \<Longrightarrow> finite V \<Longrightarrow> (\<Sum>s\<in>V. abs (p s - p (g ` s))) \<le> e"
    by (rule sample_witness[OF ea anchor[of N] e]) (rule that, assumption+)
  interpret R: fleet W p "images G" q rv hold
    by (rule fleet.intro[OF P]) (rule fleet_axioms.intro, rule images_instructions[OF instr])
  obtain H where h: "\<And>s w. s\<in>W \<Longrightarrow> length w=H \<Longrightarrow>
        1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. F n i s (take (Suc n) w))"
    using cover[OF N R.W_fin ok] by auto
  have t: "(\<Sum>s\<in>W. abs (p s - p (images G i s a))) \<le> e" for i a
    by (simp only: images_def, rule test[OF _ R.W_fin]) (auto simp: moves_def)
  have b: "1 \<le> real ?c * (e/d) + (\<Sum>n\<in>{N..<H}. real ?c * (R.cost d ^ Suc n * (C*r^n)))"
    by (rule R.cover_estimate[where F=F and B="\<lambda>n. C*r^n" and H=H and I="{N..<H}", OF t d _ _ h]) (auto intro: ref order_trans[OF N])
  show False using cost[of H] b by (simp add: R.cost_def)
qed

end
