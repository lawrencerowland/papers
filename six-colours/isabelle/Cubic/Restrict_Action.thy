theory Restrict_Action
  imports Plain_Statement
begin

section \<open>An action by permutations on a subset\<close>

definition local_extension :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> 'b \<Rightarrow> 'b" where
  "local_extension c g y = (if y\<in>range c then c (g (inv c y)) else y)"

lemma on_extension:
  "inj c \<Longrightarrow> local_extension c g (c x) = c (g x)"
  by (simp add: local_extension_def)

lemma undo_extension:
  assumes i: "inj c" and a: "\<And>x. h (g x) = x"
  shows "local_extension c h (local_extension c g y) = y"
proof (cases "y\<in>range c")
  case True
  then obtain x where e: "y=c x" by auto
  show ?thesis by (simp only: e on_extension[OF i] a)
next
  case False then show ?thesis by (simp add: local_extension_def)
qed

lemma bij_extension:
  assumes i: "inj c" and g: "bij g"
  shows "bij (local_extension c g)"
  by (rule bij_betw_byWitness[where f'="local_extension c (inv g)"])
     (auto intro: undo_extension[OF i] inv_f_f[OF bij_is_inj[OF g]] surj_f_inv_f[OF bij_is_surj[OF g]])

definition pull_events :: "('x \<Rightarrow> 'y) \<Rightarrow> 'x set set \<Rightarrow> 'y set set" where
  "pull_events c A = {F. finite F \<and> (c -` F) \<in> A}"

lemma pull_events_sub: "pull_events c A \<subseteq> Pfin" by (auto simp: pull_events_def)
lemma pull_events_all: "inj c \<Longrightarrow> pull_events c Pfin = Pfin"
  by (auto simp: pull_events_def image_subset_iff intro: finite_vimageI)

lemma pull_events_cone: "inj c \<Longrightarrow> pull_events c (cone K) = cone (c ` K)"
  by (auto simp: pull_events_def image_subset_iff intro: finite_vimageI)

lemma preimage_commutes:
  assumes g: "bij g" and h: "inj h" and e: "\<And>x. h (c x)=c (g x)"
  shows "c -` (h ` F) = g ` (c -` F)"
proof (rule set_eqI)
  fix y
  obtain x where r: "y=g x" using surjD[OF bij_is_surj[OF g],of y] by auto
  show "y\<in>c -` (h ` F) \<longleftrightarrow> y\<in>g ` (c -` F)"
    by (simp only: r vimage_eq e[symmetric] inj_image_mem_iff[OF h] inj_image_mem_iff[OF bij_is_inj[OF g]])
qed

lemma pull_events_equivariant:
  assumes g: "bij g" and h: "bij h" and e: "\<And>x. h (c x)=c (g x)"
  shows "pull_events c (image g ` A) = image h ` pull_events c A"
proof (rule set_eqI)
  fix S
  obtain F where f: "S=h ` F" using surjD[OF bij_is_surj[OF image_bij[OF h]],of S] by auto
  have fi: "finite (h ` F) \<longleftrightarrow> finite F"
    by (rule iffI) (auto intro: finite_imageD[OF _ inj_on_subset[OF bij_is_inj[OF h]]] finite_imageI)
  show "S\<in>pull_events c (image g ` A) \<longleftrightarrow> S\<in>image h ` pull_events c A"
    by (simp only: f inj_image_mem_iff[OF bij_is_inj[OF image_bij[OF h]]] pull_events_def
       mem_Collect_eq fi preimage_commutes[where c=c, OF g bij_is_inj[OF h] e]
       inj_image_mem_iff[OF bij_is_inj[OF image_bij[OF g]]])
qed

lemma pull_prob:
  assumes i: "inj c" and p: "finite_mass Pfin mu"
  shows "finite_mass Pfin (mu \<circ> pull_events c)"
proof
  interpret P: finite_mass Pfin mu by (rule p)
  show "(mu \<circ> pull_events c) Pfin = 1" by (simp add: pull_events_all[OF i] P.one)
  show "0 \<le> (mu \<circ> pull_events c) B" if "B\<subseteq>Pfin" for B
    by (simp only: comp_apply P.positive[OF pull_events_sub])
  show "(mu \<circ> pull_events c) (B\<union>C) = (mu \<circ> pull_events c) B + (mu \<circ> pull_events c) C"
    if x: "B\<subseteq>Pfin" "C\<subseteq>Pfin" "B\<inter>C={}" for B C
  proof -
    have y: "pull_events c (B\<union>C) = pull_events c B \<union> pull_events c C"
      by (auto simp: pull_events_def)
    have d: "pull_events c B \<inter> pull_events c C = {}" using x(3) by (auto simp: pull_events_def)
    show ?thesis by (simp only: comp_apply y P.add[OF pull_events_sub pull_events_sub d])
  qed
qed

theorem restrict_action:
  fixes c :: "'x \<Rightarrow> 'y"
  assumes i: "inj c" and d: "\<And>g. g\<in>D \<Longrightarrow> bij g"
    and lift: "\<And>g. g\<in>D \<Longrightarrow> \<exists>h\<in>G. bij h \<and> (\<forall>x. h (c x)=c (g x))"
    and whole: "extensively_amenable G"
  shows "extensively_amenable D"
proof -
  obtain mu where m: "extensive_mean G mu" using whole unfolding extensively_amenable_def by auto
  note a0 = m[unfolded extensive_mean_def]
  note p = a0[THEN conjunct1]
  note cone = a0[THEN conjunct2, THEN conjunct1, rule_format]
  note inv = a0[THEN conjunct2, THEN conjunct2, rule_format]
  let ?m = "mu \<circ> pull_events c"
  have a: "?m (cone K)=1" if "finite K" for K
    by (simp add: pull_events_cone[OF i] cone that)
  have b: "?m (image g ` A)=?m A" if g: "g\<in>D" and "A\<subseteq>Pfin" for g A
  proof -
    obtain h where h: "h\<in>G" "bij h" "\<And>x. h (c x)=c (g x)" using lift[OF g] by auto
    have y: "pull_events c (image g ` A) = image h ` pull_events c A"
      by (rule pull_events_equivariant[OF d[OF g] h(2)]) (rule h)
    show ?thesis by (simp only: comp_apply y inv[OF h(1) pull_events_sub])
  qed
  show ?thesis unfolding extensively_amenable_def extensive_mean_def
    by (rule exI[of _ ?m], intro conjI ballI allI impI pull_prob[OF i p] a b, assumption+)
qed

theorem extend_obstruction:
  fixes c :: "'x \<Rightarrow> 'y"
  assumes i: "inj c" and d: "\<And>g. g\<in>D \<Longrightarrow> bij g"
    and lift: "\<And>g. g\<in>D \<Longrightarrow> local_extension c g \<in> G"
    and bad: "\<not>extensively_amenable D"
  shows "\<not>extensively_amenable G"
proof
  assume a: "extensively_amenable G"
  have "extensively_amenable D"
    by (rule restrict_action[OF i _ _ a]) (rule d, assumption, rule bexI[OF _ lift],
        intro conjI bij_extension[OF i] allI, rule d, assumption, rule on_extension[OF i], assumption)
  then show False using bad by simp
qed

end
