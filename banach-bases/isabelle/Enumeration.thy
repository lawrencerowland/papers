theory Enumeration
 imports Next_Point
begin

section \<open>When all powers of ordinals are well-orderable\<close>

lemma foundation_fresh:
  assumes t: "Transset(T)" and u: "T-R\<noteq>0"
  shows "\<exists>x\<in>T-R. x\<subseteq>R"
proof -
  obtain x where x: "x\<in>T-R" and k: "\<forall>b\<in>x. b\<notin>T-R" using foundation[of "T-R"] u by blast
  have "x\<subseteq>T" using t DiffD1[OF x] unfolding Transset_def by blast
  then have "x\<subseteq>R" using k by blast
  then show ?thesis by (rule bexI[OF _ x])
qed

lemma image_code:
  assumes s: "s\<in>i -> Y" and x: "x\<subseteq>range(s)"
  shows "\<exists>U\<in>Pow(i). s``U=x"
proof -
  let ?U="{j\<in>i. s`j\<in>x}"
  have e: "s``?U=x"
  proof (rule equalityI)
    show "s``?U\<subseteq>x"
    proof (rule subsetI, erule imageE)
      fix a j assume j: "j\<in>?U" and p: "\<langle>j,a\<rangle>\<in>s"
      have "s`j\<in>x" using j by blast
      then show "a\<in>x" by (simp only: apply_equality[OF p s])
    qed
  next
    show "x\<subseteq>s``?U"
    proof (rule subsetI)
      fix a assume a: "a\<in>x"
      obtain j where p: "\<langle>j,a\<rangle>\<in>s" using subsetD[OF x a] by blast
      have j: "j\<in>i" using p fun_is_rel[OF s] by blast
      have h: "j\<in>?U" by (rule CollectI[OF j], simp only: apply_equality[OF p s] a)
      show "a\<in>s``?U" using h p by blast
    qed
  qed
  show ?thesis by (rule bexI[where x="?U"], rule e, blast)
qed

definition fresh_code :: "[i,i,i,i]\<Rightarrow>i" where
  "fresh_code(T,K,r,s) \<equiv> earliest(r,{U\<in>Pow(K). s``U\<in>T-range(s)})"

lemma transitive_wellorder:
  assumes t: "Transset(T)" and w: "wo_set(Pow(jump_cardinal(T)))"
  shows "wo_set(T)"
proof -
  let ?K="jump_cardinal(T)"
  obtain r where r: "well_ord(Pow(?K),r)" using w unfolding wo_set_def by blast
  show ?thesis
  proof (rule wellorder_by_next[where H="\<lambda>i s. s``fresh_code(T,?K,r,s)"])
    fix i s assume i: "i\<in>?K" and s: "s\<in>inj(i,T)" and n: "T-range(s)\<noteq>0"
    obtain x where x: "x\<in>T-range(s)" and z: "x\<subseteq>range(s)" using foundation_fresh[OF t n] by blast
    obtain U where u: "U\<in>Pow(i)" and k: "s``U=x" using image_code[OF inj_is_fun[OF s] z] by blast
    have h: "U\<in>Pow(?K)" by (rule PowI, rule subset_trans[OF PowD[OF u] OrdmemD[OF i Ord_jump_cardinal]])
    have q: "\<exists>U\<in>Pow(?K). s``U\<in>T-range(s)" by (rule bexI[OF _ h], subst k, rule x)
    show "s``fresh_code(T,?K,r,s)\<in>T-range(s)"
      unfolding fresh_code_def by (rule conjunct2[OF earliest_where[where P="\<lambda>U. s``U\<in>T-range(s)", OF r q]])
  qed
qed

theorem power_wellorder:
  assumes h: "\<And>i. Ord(i) \<Longrightarrow> wo_set(Pow(i))"
  shows "wo_set(Y)"
  by (rule wo_sub[OF arg_subset_eclose transitive_wellorder[OF Transset_eclose h[OF Ord_jump_cardinal]]])

section \<open>Choice, in both family and indexed forms\<close>

lemma every_set_wellordered_choice:
  assumes w: "\<forall>Y. wo_set(Y)"
  shows "\<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
proof (intro allI impI)
  fix A assume u: "0\<notin>A"
  obtain r where r: "well_ord(\<Union>A,r)" using spec[OF w, of "\<Union>A"] unfolding wo_set_def by blast
  show "\<exists>f. f\<in>(\<Prod>X\<in>A. X)"
  proof (rule exI[where x="\<lambda>X\<in>A. earliest(r,X)"], rule lam_type)
    fix X assume x: "X\<in>A"
    show "earliest(r,X)\<in>X" by (rule earliest_in[OF r], use x in blast, use u x in blast)
  qed
qed

end
