theory Grid_Words
  imports Grid_Labels
begin

lemma exact_sym:
  assumes l: "grid_labelling D"
  shows "symmetric_steps D"
proof (unfold symmetric_steps_def, intro ballI)
  fix g assume g: "g\<in>D"
  have k: "g (g x) = x" for x using l g unfolding grid_labelling_def by auto
  have "inv g=g" by (rule inv_unique_comp) (auto simp: fun_eq_iff k)
  then show "bij g \<and> inv g\<in>D" using g bij_on_involution[OF k] by simp
qed

lemma unit_word:
  assumes l: "grid_labelling D" and a: "r=1 \<or> r= -1"
  shows "\<exists>g\<in>D. g x = stride i r x"
proof -
  have mem: "stride i r x\<in>neighbours x"
    unfolding neighbours_def by (rule CollectI, rule exI[of _ i], rule exI[of _ r]) (simp add: a)
  have z: "(\<lambda>g. g x) ` D=neighbours x" using l unfolding grid_labelling_def by simp
  show ?thesis using mem by (subst (asm) z[symmetric]) auto
qed

lemma stride_word:
  assumes l: "grid_labelling D"
  shows "\<exists>g\<in>word_group D. g x=stride i t x"
proof (induct t rule: int_induct[where k=0])
  case base show ?case by (rule bexI[OF _ word_empty]) (simp add: stride_def)
next
  case (step1 k)
  then obtain g where g: "g\<in>word_group D" "g x=stride i k x" by auto
  obtain h where h: "h\<in>D" "h (g x)=stride i 1 (g x)" using unit_word[OF l,of 1 "g x" i] by auto
  show ?case by (rule bexI[OF _ comp_words[OF word_single[OF h(1)] g(1)]])
    (simp only: comp_apply h(2), simp add: g(2) stride_def fun_eq_iff)
next
  case (step2 k)
  then obtain g where g: "g\<in>word_group D" "g x=stride i k x" by auto
  obtain h where h: "h\<in>D" "h (g x)=stride i (-1) (g x)" using unit_word[OF l,of "-1" "g x" i] by auto
  show ?case by (rule bexI[OF _ comp_words[OF word_single[OF h(1)] g(1)]])
    (simp only: comp_apply h(2), simp add: g(2) stride_def fun_eq_iff)
qed

lemma transitive_six:
  assumes l: "grid_labelling D"
  shows "\<exists>g\<in>word_group D. g x=y"
proof -
  have a: "\<exists>g\<in>word_group D. g z=z(i:=y i)" for z::grid and i
    using stride_word[OF l,of z i "y i-z i"] by (simp add: stride_def)
  obtain f where f: "f\<in>word_group D" "f x=x(Ax:=y Ax)" using a[of x Ax] by auto
  obtain g where g: "g\<in>word_group D" "g (f x)=(f x)(Ay:=y Ay)" using a[of "f x" Ay] by auto
  obtain h where h: "h\<in>word_group D" "h (g (f x))=(g (f x))(Az:=y Az)" using a[of "g (f x)" Az] by auto
  show ?thesis
    by (rule bexI[OF _ comp_words[OF h(1) comp_words[OF g(1) f(1)]]],
        simp only: comp_apply h(2), simp only: g(2), simp only: f(2), rule ext, rename_tac i, case_tac i)
       simp_all
qed

theorem encoded_obstruction:
  fixes c :: "grid \<Rightarrow> cell"
  assumes family: "family L" and bad: "\<not>extensively_amenable (hops L)"
    and s: "proper_six A B" and i: "inj c"
    and lifts: "\<forall>g\<in>hops L. \<exists>h\<in>word_group (six A B). \<forall>x. h (c x) = c (g x)"
  shows "\<not>extensively_amenable (word_group (encoded ` six A B))"
proof
  let ?D = "encoded ` six A B"
  let ?c = "unpack_cell \<circ> c"
  assume m: "extensively_amenable (word_group ?D)"
  have u: "inj ?c" by (rule injI, simp only: comp_apply inj_eq[OF label_inj] inj_eq[OF i])
  have v: "permutation_group (word_group ?D)"
    by (rule generated_group[OF exact_sym[OF support_size[OF s]]])
  have up: "\<exists>h\<in>word_group ?D. bij h \<and> (\<forall>x. h (?c x)=?c (g x))" if g: "g\<in>hops L" for g
  proof -
    obtain h where h: "h\<in>word_group (six A B)" "\<And>x. h (c x)=c (g x)"
      using lifts[THEN bspec, OF g] by auto
    have inD: "encoded h\<in>word_group ?D" by (rule encoded_lift[OF h(1)])
    have bh: "bij (encoded h)" using v inD unfolding permutation_group_def by auto
    show ?thesis by (rule bexI[OF _ inD], rule conjI[OF bh]) (simp add: encoded_def h(2))
  qed
  have "extensively_amenable (hops L)" by (rule restrict_action[OF u _ _ m])
    (rule valid_hops_bij[OF family], assumption, rule up, assumption)
  then show False using bad by simp
qed

end
