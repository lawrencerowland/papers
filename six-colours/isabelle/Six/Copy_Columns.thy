theory Copy_Columns
  imports Same_Grid
begin

section \<open>A single word works on all the replicas at once\<close>

lemma word_representatives:
  assumes part: "\<forall>g\<in>J. \<exists>h\<in>word_group D. \<forall>x. h (c x)=c (g x)"
    and full: "f\<in>word_group J"
  shows "\<exists>h\<in>word_group D. \<forall>x. h (c x)=c (f x)"
proof -
  obtain w where w: "set w \<subseteq> J" "f=fold id w" using full unfolding word_group_def by auto
  show ?thesis unfolding w(2) using w(1)
  proof (induct w)
    case Nil
    show ?case by (rule bexI[OF _ word_empty]) simp
  next
    case (Cons g w)
    have g: "g\<in>J" using Cons.prems by simp
    obtain a where a: "a\<in>word_group D" "\<And>x. a (c x)=c (g x)"
      using bspec[OF part g] by auto
    obtain b where b: "b\<in>word_group D" "\<And>x. b (c x)=c (fold id w x)"
      using Cons.hyps[OF subset_trans[OF set_subset_Cons Cons.prems]] by blast
    show ?case by (rule bexI[OF _ comp_words[OF b(1) a(1)]]) (simp only: fold_simps comp_apply a(2) b(2), simp)
  qed
qed

theorem parallel_board:
  obtains V e where "board V" "\<forall>x. x\<notin>oct \<longrightarrow> (\<forall>j. standard j x=V j x)"
    "\<not>extensively_amenable (word_group (range V))" "inj e"
    "\<forall>g\<in>moves lattice_move. \<exists>h\<in>word_group (range V). \<forall>z. h (e z)=e (g z)"
proof -
  obtain L where l: "family L" "\<not>extensively_amenable (hops L)"
    "\<forall>g\<in>moves lattice_move. \<exists>h\<in>word_group (hops L). \<forall>z. h (main_site z)=main_site (g z)"
    by (rule routed_model)
  obtain A B c where a: "proper_six A B" "periodic_elsewhere A B" "inj c"
    "\<forall>g\<in>hops L. \<exists>h\<in>word_group (six A B). \<forall>x. h (c x) = c (g x)"
    using six_simulation_periodic[OF l(1)] by (elim exE conjE) (rule that, assumption+)
  let ?e = "unpack_cell \<circ> c \<circ> main_site"
  let ?V = "layout A B"
  have u: "inj ?e"
    by (rule injI, simp only: comp_apply inj_eq[OF label_inj] inj_eq[OF a(3)] inj_eq[OF main_injection])
  have v: "board ?V" by (rule board_intro, subst layout_image, rule support_size[OF a(1)])
  have eq: "standard j x=?V j x" if "x\<notin>oct" for j x
    by (rule same_outside[OF a(2) that, symmetric])
  have neg: "\<not>extensively_amenable (word_group (range ?V))"
    by (subst layout_image, rule encoded_obstruction[OF l(1,2) a(1,3,4)])
  have up: "\<exists>h\<in>word_group (range ?V). \<forall>z. h (?e z)=?e (g z)" if g: "g\<in>moves lattice_move" for g
  proof -
    obtain f where f: "f\<in>word_group (hops L)" "\<And>z. f (main_site z)=main_site (g z)"
      using bspec[OF l(3) g] by blast
    obtain h where h: "h\<in>word_group (six A B)" "\<And>x. h (c x)=c (f x)"
      using word_representatives[OF a(4) f(1)] by blast
    show ?thesis by (subst layout_image, rule bexI[OF _ encoded_lift[OF h(1)]])
      (simp add: encoded_def h(2) f(2))
  qed
  show thesis by (rule that[OF v _ neg u], intro allI impI, rule eq, assumption,
      rule ballI, rule up, assumption)
qed

theorem copy_columns:
  "\<exists>V C. board V \<and> (\<forall>x. x\<notin>oct \<longrightarrow> (\<forall>j. standard j x=V j x)) \<and>
     \<not>extensively_amenable (word_group (range V)) \<and>
     (\<forall>(j::nat) k x y. valid x \<longrightarrow> valid y \<longrightarrow> C j x=C k y \<longrightarrow> j=k \<and> x=y) \<and>
     (\<forall>i l. \<exists>h\<in>word_group (range V). \<forall>j x. valid x \<longrightarrow> h (C j x)=C j (move i l x))"
proof -
  obtain V e where a: "board V" "\<forall>x. x\<notin>oct \<longrightarrow> (\<forall>j. standard j x=V j x)"
    "\<not>extensively_amenable (word_group (range V))" "inj e"
    "\<forall>g\<in>moves lattice_move. \<exists>h\<in>word_group (range V). \<forall>z. h (e z)=e (g z)"
    by (rule parallel_board)
  let ?C="\<lambda>j x. e (locate j x)"
  have one: "j=k \<and> x=y" if x: "valid x" and y: "valid y" and z: "?C j x=?C k y" for j k x y
    by (rule locate_inj[OF x y injD[OF a(4) z]])
  have up: "\<exists>h\<in>word_group (range V). \<forall>j x. valid x \<longrightarrow> h (?C j x)=?C j (move i l x)" for i l
  proof -
    have d: "lattice_move i l\<in>moves lattice_move" unfolding moves_def by (rule CollectI, rule exI[of _ i], rule exI[of _ l], simp)
    obtain h where h: "h\<in>word_group (range V)" "\<And>z. h (e z)=e (lattice_move i l z)"
      using bspec[OF a(5) d] by blast
    show ?thesis by (rule bexI[OF _ h(1)]) (simp add: h(2) move_on_copy)
  qed
  show ?thesis
    apply (rule exI[of _ V], rule exI[of _ ?C])
    apply (rule conjI[OF a(1)], rule conjI[OF a(2)], rule conjI[OF a(3)], rule conjI)
     apply (intro allI impI, rule one)
       apply assumption+
    by (intro allI up)
qed

end
