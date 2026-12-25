theory Word_Colours
  imports Square_Actions
begin

section \<open>Lexicographic elimination on finite permutations\<close>

type_synonym nperm = "nat \<Rightarrow> nat"

definition earlier :: "nperm \<Rightarrow> nperm \<Rightarrow> bool" where
  "earlier g h \<longleftrightarrow> (\<exists>i. (\<forall>j<i. g j = h j) \<and> g i < h i)"

lemma earlier_irrefl [simp]: "\<not> earlier g g"
  by (simp add: earlier_def)

lemma earlier_trans:
  assumes "earlier g h" "earlier h k"
  shows "earlier g k"
proof -
  obtain i where i: "\<forall>l<i. g l=h l" "g i<h i" using assms(1) unfolding earlier_def by blast
  obtain j where j: "\<forall>l<j. h l=k l" "h j<k j" using assms(2) unfolding earlier_def by blast
  show ?thesis unfolding earlier_def
  proof (intro exI[of _ "min i j"] conjI)
    show "\<forall>l<min i j. g l=k l" using i j by auto
    show "g (min i j) < k (min i j)" using i j
      by (cases i j rule: linorder_cases) (auto intro: less_trans)
  qed
qed

lemma first_motion:
  assumes p: "p permutes (S::nat set)" and ne: "p \<noteq> id"
  obtains i where "i\<in>S" "p i\<in>S" "i<p i" "\<forall>j<i. p j=j"
proof -
  let ?i = "LEAST i. p i\<noteq>i"
  have ex: "\<exists>i. p i\<noteq>i" using ne by (auto simp: fun_eq_iff)
  have diff: "p ?i\<noteq>?i" by (rule LeastI_ex[OF ex])
  have mem: "?i\<in>S" by (rule ccontr) (use permutes_not_in[OF p] diff in blast)
  have eq: "\<forall>j<?i. p j=j" by (intro allI impI) (use not_less_Least[of _ "\<lambda>j. p j\<noteq>j"] in blast)
  have "\<not> p ?i < ?i"
  proof
    assume "p ?i < ?i"
    then have "p (p ?i) = p ?i" using eq by blast
    then show False using injD[OF permutes_inj[OF p], of "p ?i" "?i"] diff by blast
  qed
  then have step: "?i < p ?i" using diff by simp
  show thesis by (rule that[OF mem _ step eq]) (simp add: permutes_in_image[OF p] mem)
qed

definition climbs :: "nperm \<Rightarrow> nat set \<Rightarrow> bool" where
  "climbs g S \<longleftrightarrow> (\<forall>i\<in>S. \<forall>j\<in>S. i<j \<longrightarrow> g i<g j)"

lemma climb_first:
  assumes g: "climbs g S" and p: "p permutes S" and ne: "p \<noteq> id"
  shows "earlier g (g \<circ> p)"
proof -
  obtain i where i: "i\<in>S" "p i\<in>S" "i<p i" "\<forall>j<i. p j=j" by (rule first_motion[OF p ne])
  then have "g i<g (p i)" using g unfolding climbs_def by blast
  then show ?thesis unfolding earlier_def by (intro exI[of _ i]) (simp add: i)
qed

lemma fewer_colours:
  fixes g :: nperm
  assumes fin: "finite X" and inj: "inj g"
    and small: "\<And>S. S \<subseteq> X \<Longrightarrow> climbs g S \<Longrightarrow> card S<t"
  obtains r :: nperm where "card (r ` X)<t" "\<forall>i\<in>X. \<forall>j\<in>X. i<j \<longrightarrow> r i=r j \<longrightarrow> g j<g i"
proof -
  let ?A = "\<lambda>i. {S. S\<subseteq>X \<and> i\<in>S \<and> (\<forall>j\<in>S. j\<le>i) \<and> climbs g S}"
  let ?r = "\<lambda>i. Max (card ` ?A i)"
  have finite: "\<And>i. finite (card ` ?A i)" by (rule finite_imageI, rule finite_subset[of _ "Pow X"]) (auto simp: fin)
  have sing: "\<And>i. i\<in>X \<Longrightarrow> {i}\<in>?A i" by (auto simp: climbs_def)
  have attain: "\<And>i. i\<in>X \<Longrightarrow> \<exists>S\<in>?A i. ?r i=card S"
  proof -
    fix i assume i: "i\<in>X"
    have "card ` ?A i \<noteq> {}" using sing[OF i] by blast
    then have "?r i\<in>card ` ?A i" by (rule Max_in[OF finite[of i]])
    then show "\<exists>S\<in>?A i. ?r i=card S" by (simp only: image_iff)
  qed
  have sub: "?r ` X \<subseteq> {0<..<t}"
  proof
    fix n assume "n\<in>?r ` X"
    then obtain i where i: "i\<in>X" "n=?r i" by blast
    obtain S where s: "S\<in>?A i" "?r i=card S" using attain[OF i(1)] by blast
    have "card S<t" using small[of S] s(1) by blast
    moreover have "0<card S" using s(1) fin by (auto intro: card_gt_0_iff[THEN iffD2] finite_subset)
    ultimately show "n\<in>{0<..<t}" using i(2) s(2) by simp
  qed
  have pos: "0<t" using small[of "{}"] by (simp add: climbs_def)
  have "card (?r ` X) \<le> card {0<..<t}" by (rule card_mono[OF _ sub]) simp
  then have few: "card (?r ` X)<t" using pos by simp
  show thesis
  proof (rule that[OF few], intro ballI impI)
    fix i j assume i: "i\<in>X" and j: "j\<in>X" and lt: "i<j" and eq: "?r i=?r j"
    have neq: "g i\<noteq>g j" using inj lt by (auto simp: inj_def)
    show "g j<g i"
    proof (rule ccontr)
      assume "\<not>g j<g i"
      then have inc: "g i<g j" using neq by simp
      obtain S where S: "S\<in>?A i" "?r i=card S" using attain[OF i] by blast
      have le: "\<And>x. x\<in>S \<Longrightarrow> x\<le>i" using S(1) by blast
      have b: "\<And>x. x\<in>S \<Longrightarrow> g x\<le>g i"
      proof -
        fix x assume x: "x\<in>S"
        show "g x\<le>g i"
        proof (cases "x=i")
          case False
          have "x<i" using le[OF x] False by simp
          then have "g x<g i" using S(1) x unfolding climbs_def by blast
          then show ?thesis by simp
        qed simp
      qed
      have lim: "\<And>x. x\<in>S \<Longrightarrow> x<j" by (rule le_less_trans[OF le lt], assumption)
      have strict: "\<And>x. x\<in>S \<Longrightarrow> g x<g j" by (rule le_less_trans[OF b inc], assumption)
      have large: "insert j S\<in>?A j"
        using S(1) j lim strict unfolding climbs_def by (auto simp: less_imp_le, meson less_asym)
      have "card (insert j S) \<le> ?r j" by (rule Max_ge[OF finite]) (use large in blast)
      moreover have "finite S" by (rule finite_subset[OF _ fin]) (use S in blast)
      moreover have "j\<notin>S" using lt le by fastforce
      ultimately show False using eq S(2) by simp
    qed
  qed
qed

lemma big_colour:
  assumes fin: "finite (X::nat set)" and few: "card (r ` X)<t"
    and bound: "(t-1)*(t-1)<card X"
  obtains S where "S\<subseteq>X" "t\<le>card S" "\<forall>i\<in>S. \<forall>j\<in>S. r i=r j"
proof (rule ccontr)
  assume no: "\<not> thesis"
  let ?F = "\<lambda>c. {i\<in>X. r i=c}"
  have upper: "\<And>c. card (?F c) \<le> t-1"
  proof -
    fix c
    have "\<not> t\<le>card (?F c)" by (intro notI, rule notE[OF no], rule that[where S="?F c"]) auto
    then show "card (?F c)\<le>t-1" by simp
  qed
  have "card X = (\<Sum>x\<in>X. \<Sum>c\<in>r ` X. if c=r x then 1 else 0)"
    by (simp add: fin)
  also have "\<dots> = (\<Sum>c\<in>r ` X. card (?F c))"
    by (subst sum.swap) (simp add: sum.If_cases fin eq_commute Int_def)
  also have "\<dots> \<le> (\<Sum>c\<in>r ` X. t-1)" by (intro sum_mono upper)
  also have "\<dots> \<le> (t-1)*(t-1)" using few by (simp add: mult_le_mono1, arith)
  finally show False using bound by simp
qed

end
