theory Code_Steps
  imports Code_Address
begin

definition periodic_elsewhere :: "(ax \<Rightarrow> cell \<Rightarrow> cell) \<Rightarrow> (ax \<Rightarrow> cell \<Rightarrow> cell) \<Rightarrow> bool" where
  "periodic_elsewhere A B \<longleftrightarrow> B=across_face \<and> (\<forall>c. c\<notin>oct \<longrightarrow> (\<forall>i b. A i (c,b)=(c,bit_flip i b)))"

lemma code_word_power:
  assumes g: "g\<in>word_group D"
  shows "(g ^^ n)\<in>word_group D"
proof (induction n)
  case 0 show ?case by (simp add: id_def[symmetric])
next
  case (Suc n) show ?case by (simp only: funpow_Suc_right, rule comp_words[OF Suc.IH g])
qed

context codebook
begin

abbreviation wall where "wall \<equiv> local_bit rename_at"
abbreviation paint where "paint \<equiv> six wall across_face"
abbreviation built where "built \<equiv> word_group paint"

lemma marks_inside: "marked c i \<Longrightarrow> c\<in>oct"
proof -
  assume a: "marked c i"
  obtain U where b: "(i,U)\<in>L" "decoded c\<in>U" using a unfolding marked_def by auto
  have "decoded c\<in>oct" using good b by (auto simp: family_def)
  then show "c\<in>oct" by (simp add: oct_def decoded_def pos_imp_zdiv_nonneg_iff pos)
qed

lemma periodic_paint: "periodic_elsewhere wall across_face"
proof -
  have a: "rename_at c=id" if "c\<notin>oct" for c
  proof -
    have "\<not>(\<exists>i. marked c i)" using that marks_inside by auto
    then show ?thesis by (simp add: rename_at_def)
  qed
  show ?thesis by (simp add: periodic_elsewhere_def a)
qed

lemma wall_member: "wall j\<in>built" by (intro word_single local_in_six)
lemma face_member: "across_face j\<in>built" by (intro word_single across_in_six)

definition forth where "forth i = wall i \<circ> across_face i"
definition retreat where "retreat i = across_face i \<circ> wall i"

lemma forth_member: "(forth i ^^ n)\<in>built"
  unfolding forth_def by (intro code_word_power comp_words wall_member face_member)
lemma retreat_member: "(retreat i ^^ n)\<in>built"
  unfolding retreat_def by (intro code_word_power comp_words wall_member face_member)

lemma forth_step:
  assumes "lane i c"
  shows "forth i (c,b) = (stride i (if b i then 1 else -1) c,b)"
  by (simp add: forth_def lane_names[OF stride_lane[OF assms]])

lemma retreat_step:
  assumes "lane i c"
  shows "retreat i (c,b) = (stride i (if b i then -1 else 1) c,b)"
  by (simp add: retreat_def lane_names[OF assms])

lemma forth_steps:
  assumes "lane i c"
  shows "(forth i ^^ n) (c,b) = (stride i (if b i then int n else -int n) c,b)"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  show ?case
    by (simp only: funpow.simps comp_apply Suc.IH forth_step[OF stride_lane[OF assms]])
       (cases "b i", simp_all add: code_stride_add algebra_simps)
qed

lemma retreat_steps:
  assumes "lane i c"
  shows "(retreat i ^^ n) (c,b) = (stride i (if b i then -int n else int n) c,b)"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  show ?case
    by (simp only: funpow.simps comp_apply Suc.IH retreat_step[OF stride_lane[OF assms]])
       (cases "b i", simp_all add: code_stride_add algebra_simps)
qed

end

end
