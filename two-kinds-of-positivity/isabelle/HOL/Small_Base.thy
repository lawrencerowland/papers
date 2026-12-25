theory Small_Base
  imports "HOL-Combinatorics.Permutations"
begin

section \<open>A short base in the absence of a three-cycle\<close>

definition tri_cycle :: "('a\<Rightarrow>'a) \<Rightarrow> bool" where
  "tri_cycle p \<longleftrightarrow> (\<exists>a b c. a\<noteq>b \<and> a\<noteq>c \<and> b\<noteq>c \<and> p a=b \<and> p b=c \<and> p c=a \<and>
                          (\<forall>x. x\<noteq>a \<longrightarrow> x\<noteq>b \<longrightarrow> x\<noteq>c \<longrightarrow> p x=x))"

lemma single_meeting:
  assumes gi: "bij g" and hi: "bij h" and ga: "g a\<noteq>a" and ha: "h a\<noteq>a"
    and only: "\<And>x. g x\<noteq>x \<Longrightarrow> h x\<noteq>x \<Longrightarrow> x=a"
  shows "tri_cycle ((g \<circ> h) \<circ> inv (h \<circ> g))"
proof -
  let ?C = "(g \<circ> h) \<circ> inv (h \<circ> g)"
  have gfix: "\<And>x. h x\<noteq>x \<Longrightarrow> x\<noteq>a \<Longrightarrow> g x=x" using only by blast
  have hfix: "\<And>x. g x\<noteq>x \<Longrightarrow> x\<noteq>a \<Longrightarrow> h x=x" using only by blast
  have bh: "h (g a)=g a" by (rule hfix[OF _ ga]) (use ga gi in \<open>auto simp: bij_def inj_eq\<close>)
  have cg: "g (h a)=h a" by (rule gfix[OF _ ha]) (use ha hi in \<open>auto simp: bij_def inj_eq\<close>)
  have diff: "g a\<noteq>h a" using ga bh ha hi by (metis bij_is_inj injD)
  have ih: "inv h a\<noteq>a" using ha surj_f_inv_f[OF bij_is_surj[OF hi], of a] by metis
  have ig: "inv g a\<noteq>a" using ga surj_f_inv_f[OF bij_is_surj[OF gi], of a] by metis
  have p: "h (inv h a)=a" by (simp add: surj_f_inv_f[OF bij_is_surj[OF hi]])
  have q: "g (inv g a)=a" by (simp add: surj_f_inv_f[OF bij_is_surj[OF gi]])
  have hg: "h (inv g a)=inv g a" by (rule hfix[OF _ ig]) (use ig q in auto)
  have gh: "g (inv h a)=inv h a" by (rule gfix[OF _ ih]) (use ih p in auto)
  have b: "bij (h \<circ> g)" by (rule bij_comp[OF gi hi])
  have form: "\<And>x. ?C (h (g x))=g (h x)"
    using inv_f_f[OF bij_is_inj[OF b]] by simp
  have first: "?C a=g a" using form[of "inv h a"] by (simp only: gh p)
  have second: "?C (g a)=h a" using form[of a] by (simp only: bh cg)
  have third: "?C (h a)=a" using form[of "inv g a"] by (simp only: hg q)
  have rest: "\<And>x. x\<noteq>a \<Longrightarrow> x\<noteq>g a \<Longrightarrow> x\<noteq>h a \<Longrightarrow> ?C x=x"
  proof -
    fix x assume other: "x\<noteq>a" "x\<noteq>g a" "x\<noteq>h a"
    obtain y where y: "x=h (g y)" using bij_is_surj[OF b] unfolding surj_def by auto
    have ya: "y\<noteq>a" using other(2) y bh by auto
    have eq: "g (h y)=h (g y)"
    proof (cases "g y=y")
      case True
      show ?thesis
      proof (cases "h y=y")
        case True then show ?thesis using \<open>g y=y\<close> by simp
      next
        case False
        have "h y\<noteq>a" using other(1) y True by simp
        then have "g (h y)=h y" using gfix[of "h y"] hi False by (metis bij_is_inj injD)
        then show ?thesis using True by simp
      qed
    next
      case False
      have y1: "h y=y" using hfix[OF False ya] .
      have "g y\<noteq>a" using y other(3) by auto
      then have "h (g y)=g y" using hfix[of "g y"] gi False by (metis bij_is_inj injD)
      then show ?thesis using y1 by simp
    qed
    show "?C x=x" using form[of y] eq by (simp only: y)
  qed
  show ?thesis unfolding tri_cycle_def
    by (rule exI[of _ a], rule exI[of _ "g a"], rule exI[of _ "h a"], intro conjI)
       (rule not_sym[OF ga], rule not_sym[OF ha], rule diff, rule first, rule second, rule third, intro allI impI, rule rest, assumption+)
qed

definition base_for :: "('a\<Rightarrow>'a) set \<Rightarrow> 'a set \<Rightarrow> bool" where
  "base_for K D \<longleftrightarrow> (\<forall>p\<in>K. (\<forall>x\<in>D. p x=x) \<longrightarrow> p=id)"

theorem half_base:
  assumes f: "finite X" and pm: "\<And>p. p\<in>K \<Longrightarrow> p permutes X"
    and comp: "\<And>g h. g\<in>K \<Longrightarrow> h\<in>K \<Longrightarrow> g \<circ> h \<in> K"
    and inverse: "\<And>g. g\<in>K \<Longrightarrow> inv g \<in> K"
    and ban: "\<And>g. g\<in>K \<Longrightarrow> \<not>tri_cycle g"
  shows "\<exists>D\<subseteq>X. 2 * card D \<le> card X \<and> base_for K D"
proof -
  have fixed: "\<And>p. p\<in>K \<Longrightarrow> (\<forall>x\<in>X. p x=x) \<Longrightarrow> p=id"
    by (rule ext, auto, metis permutes_not_in pm)
  have full: "base_for K X" using fixed by (simp add: base_for_def)
  let ?F = "{D. D\<subseteq>X \<and> base_for K D}"
  have fin: "finite (card ` ?F)" by (rule finite_imageI, rule finite_subset[of _ "Pow X"]) (auto simp: f)
  have mem: "X\<in>?F" using full by simp
  have nz: "card ` ?F\<noteq>{}" using mem by blast
  obtain D where D: "D\<in>?F" "Min (card ` ?F)=card D"
    using Min_in[OF fin nz] by (auto simp only: image_iff)
  have sub: "D\<subseteq>X" and base: "base_for K D" using D by auto
  have small: "\<And>T. T\<subseteq>X \<Longrightarrow> card T < card D \<Longrightarrow> \<exists>g\<in>K. g \<noteq> id \<and> (\<forall>x\<in>T. g x=x)"
  proof -
    fix T assume t: "T\<subseteq>X" and lt: "card T<card D"
    have "\<not>base_for K T"
    proof
      assume "base_for K T"
      then have "card T \<in> card ` ?F" using t by auto
      then have "Min (card ` ?F) \<le> card T" by (rule Min_le[OF fin])
      then show False using D(2) lt by simp
    qed
    then show "\<exists>g\<in>K. g\<noteq>id \<and> (\<forall>x\<in>T. g x=x)" unfolding base_for_def by blast
  qed
  have size: "2 * card D \<le> card X"
  proof (rule ccontr)
    have fd: "finite D" by (rule finite_subset[OF sub f])
    assume "\<not>2 * card D \<le> card X"
    then have less: "card (X-D)<card D" using card_Diff_subset[OF fd sub] by arith
    obtain g where g: "g\<in>K" "g\<noteq>id" "\<forall>x\<in>X-D. g x=x" using small[OF Diff_subset less] by blast
    obtain a where a: "a\<in>D" "g a\<noteq>a" using g base unfolding base_for_def by blast
    have drop: "card (D-{a})<card D" by (rule psubset_card_mono[OF fd]) (use a(1) in blast)
    obtain h where h: "h\<in>K" "h\<noteq>id" "\<forall>x\<in>D-{a}. h x=x"
      using small[OF subset_trans[OF Diff_subset sub] drop] by blast
    have ha: "h a\<noteq>a" using h base unfolding base_for_def by blast
    have only: "\<And>x. g x\<noteq>x \<Longrightarrow> h x\<noteq>x \<Longrightarrow> x=a"
    proof -
      fix x assume moves: "g x\<noteq>x" "h x\<noteq>x"
      have "x\<in>X" using moves(1) permutes_not_in[OF pm[OF g(1)], of x] by blast
      then show "x=a" using moves g(3) h(3) by blast
    qed
    have cycle: "tri_cycle ((g \<circ> h) \<circ> inv (h \<circ> g))"
      by (rule single_meeting[OF permutes_bij[OF pm[OF g(1)]] permutes_bij[OF pm[OF h(1)]] a(2) ha only])
    show False by (rule notE[OF ban[OF comp[OF comp[OF g(1) h(1)] inverse[OF comp[OF h(1) g(1)]]]] cycle])
  qed
  show ?thesis by (rule exI[of _ D]) (use sub base size in auto)
qed

end
