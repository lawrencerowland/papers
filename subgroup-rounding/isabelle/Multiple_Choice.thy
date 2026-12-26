theory Multiple_Choice
 imports Even_Blocks
begin

section \<open>Use one basis for the entire family\<close>

definition answer_set :: "[i,i,i,i]\<Rightarrow>i" where
  "answer_set(L,B,f,C) \<equiv> (\<Union>x\<in>C. local_support(L,C,marker(L,B,f,C,x)))"

lemma answer_correct:
  assumes f: "zcoords(points(L),even_blocks(L),B,f)" and c: "C\<in>L" and n: "C\<noteq>0"
  shows "answer_set(L,B,f,C)\<in>Fin(C)-{0}"
proof -
  let ?a="\<lambda>x. local_support(L,C,marker(L,B,f,C,x))"
  obtain x where x: "x\<in>C" using n by blast
  have u: "answer_set(L,B,f,C)=?a(x)"
  proof (unfold answer_set_def, rule equalityI, rule subsetI, erule UN_E)
    fix z y assume y: "y\<in>C" and a: "z\<in>?a(y)"
    show "z\<in>?a(x)" using a by (simp only: marker_same[OF f c y x])
  next
    show "?a(x)\<subseteq>(\<Union>y\<in>C. ?a(y))" by (rule UN_upper[OF x])
  qed
  show ?thesis by (subst u, rule marker_lands[OF f c x])
qed

theorem one_basis:
  assumes n: "0\<notin>L" and f: "zcoords(points(L),even_blocks(L),B,f)"
  shows "\<exists>s. s\<in>(\<Prod>C\<in>L. Fin(C)-{0})"
  by (rule exI[where x="\<lambda>C\<in>L. answer_set(L,B,f,C)"], rule lam_type, rule answer_correct[OF f], assumption, use n in blast)

definition multiples where "multiples \<equiv> \<forall>L. 0\<notin>L \<longrightarrow> (\<exists>s. s\<in>(\<Prod>C\<in>L. Fin(C)-{0}))"

definition even_bases where
  "even_bases \<equiv> \<forall>L. 0\<notin>L \<longrightarrow> (\<exists>B f. zcoords(points(L),even_blocks(L),B,f))"

definition NS_doubles where
  "NS_doubles \<equiv> \<forall>A H. zsub(A,H) \<and> (\<forall>w\<in>wordsZ(A). wd(A,w)\<in>H) \<longrightarrow> (\<exists>B f. zcoords(A,H,B,f))"

theorem all_to_doubles: "NS_ab \<Longrightarrow> NS_doubles"
  unfolding NS_ab_def NS_doubles_def by (blast 5)

theorem doubles_to_even:
  assumes d: "NS_doubles"
  shows "even_bases"
proof (unfold even_bases_def, intro allI impI)
  fix L assume "0\<notin>L"
  have h: "zsub(points(L),even_blocks(L)) \<and> (\<forall>w\<in>wordsZ(points(L)). wd(points(L),w)\<in>even_blocks(L))"
    by (rule conjI[OF even_group], rule ballI, erule even_doubles)
  show "\<exists>B f. zcoords(points(L),even_blocks(L),B,f)"
    by (rule mp[OF spec[OF spec[OF d[unfolded NS_doubles_def]]] h])
qed

theorem even_to_multiple:
  assumes e: "even_bases"
  shows "multiples"
proof (unfold multiples_def, intro allI impI)
  fix L assume n: "0\<notin>L"
  obtain B f where f: "zcoords(points(L),even_blocks(L),B,f)"
    using mp[OF spec[OF e[unfolded even_bases_def]] n] by blast
  show "\<exists>s. s\<in>(\<Prod>C\<in>L. Fin(C)-{0})" by (rule one_basis[OF n f])
qed

theorem NS_ab_implies_MC: "NS_ab \<Longrightarrow> \<forall>L. 0\<notin>L \<longrightarrow> (\<exists>s. s\<in>(\<Prod>C\<in>L. Fin(C)-{0}))"
  by (rule even_to_multiple[OF doubles_to_even[OF all_to_doubles], unfolded multiples_def], assumption)

end
