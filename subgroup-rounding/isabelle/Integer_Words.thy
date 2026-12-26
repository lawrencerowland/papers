theory Integer_Words
 imports Finite_Tally
begin

section \<open>Integer parity in ZF\<close>

definition oddz :: "i\<Rightarrow>o" where "oddz(a) \<equiv> a zmod #2 = #1"

lemma parity_cases: "a zmod #2 = #0 \<or> a zmod #2 = #1"
proof -
  let ?v = "a zmod #2"
  have t: "#0 $< #2" by simp
  have low: "#0 $\<le> ?v" by (rule pos_mod_sign[OF t])
  have hi: "?v $< #2" by (rule pos_mod_bound[OF t])
  have top: "?v $\<le> #1" by (rule iffD1[OF zless_add1_iff_zle], simp add: hi)
  show ?thesis
  proof (cases "?v $< #1")
    case True
    have u: "?v $\<le> #0" by (rule iffD1[OF zless_add1_iff_zle], simp add: True)
    show ?thesis by (rule disjI1, rule zle_anti_sym[OF u low], simp_all)
  next
    case False
    have u: "#1 $\<le> ?v" by (rule iffD1[OF not_zless_iff_zle False])
    show ?thesis by (rule disjI2, rule zle_anti_sym[OF top u], simp_all)
  qed
qed

lemma oddz_zero [simp]: "\<not>oddz(#0)" unfolding oddz_def by simp
lemma oddz_one [simp]: "oddz(#1)" unfolding oddz_def by simp

lemma oddz_plus:
  "oddz(a $+ b) \<longleftrightarrow> (oddz(a) \<and> \<not>oddz(b)) \<or> (oddz(b) \<and> \<not>oddz(a))"
  unfolding oddz_def
  apply (subst zmod_zadd1_eq)
  apply (insert parity_cases[of a] parity_cases[of b])
  apply (elim disjE)
  apply (simp_all)
  done

lemma oddz_neg [simp]: "oddz($- a) \<longleftrightarrow> oddz(a)"
proof -
  have "\<not>oddz(a $+ ($- a))" by simp
  then show ?thesis by (simp only: oddz_plus, blast)
qed

lemma oddz_sub:
  "oddz(a $- b) \<longleftrightarrow> (oddz(a) \<and> \<not>oddz(b)) \<or> (oddz(b) \<and> \<not>oddz(a))"
  by (simp only: zdiff_def oddz_plus oddz_neg)

lemma oddz_twice [simp]: "\<not>oddz(#2 $* a)" unfolding oddz_def by simp

lemma twice_integer: "x $+ x = #2 $* x"
  using zadd_zmult_distrib[of "#1" "#1" x] by simp

section \<open>The free abelian group on an arbitrary set\<close>

definition wsupp :: "[i,i]\<Rightarrow>i" where "wsupp(A,x) \<equiv> {a\<in>A. x`a\<noteq>#0}"

definition wordsZ :: "i\<Rightarrow>i" where "wordsZ(A) \<equiv> {x\<in>A -> int. Finite(wsupp(A,x))}"

definition wz :: "i\<Rightarrow>i" where "wz(A) \<equiv> (\<lambda>a\<in>A. #0)"
definition wu :: "[i,i]\<Rightarrow>i" where "wu(A,x) \<equiv> (\<lambda>a\<in>A. if a=x then #1 else #0)"
definition wp :: "[i,i,i]\<Rightarrow>i" where "wp(A,x,y) \<equiv> (\<lambda>a\<in>A. x`a $+ y`a)"
definition wm :: "[i,i,i]\<Rightarrow>i" where "wm(A,x,y) \<equiv> (\<lambda>a\<in>A. x`a $- y`a)"
definition wd :: "[i,i]\<Rightarrow>i" where "wd(A,x) \<equiv> (\<lambda>a\<in>A. #2 $* (x`a))"
definition wh :: "[i,i]\<Rightarrow>i" where "wh(A,x) \<equiv> (\<lambda>a\<in>A. (x`a) zdiv #2)"
lemma wfun: "x\<in>wordsZ(A) \<Longrightarrow> x\<in>A -> int" unfolding wordsZ_def by blast
lemma wentry: "\<lbrakk>x\<in>wordsZ(A); a\<in>A\<rbrakk> \<Longrightarrow> x`a\<in>int" by (rule apply_type, rule wfun, assumption+)
lemma wsfin: "x\<in>wordsZ(A) \<Longrightarrow> Finite(wsupp(A,x))" unfolding wordsZ_def by blast
lemma wsFin: "x\<in>wordsZ(A) \<Longrightarrow> wsupp(A,x)\<in>Fin(A)"
  by (rule Finite_Fin, rule wsfin, assumption, unfold wsupp_def, blast)
lemma wsoutside: "\<lbrakk>i\<in>A; i\<notin>wsupp(A,x)\<rbrakk> \<Longrightarrow> x`i=#0" unfolding wsupp_def by blast

lemma wz_at [simp]: "a\<in>A \<Longrightarrow> wz(A)`a=#0" unfolding wz_def by (rule beta)
lemma wu_at [simp]: "a\<in>A \<Longrightarrow> wu(A,x)`a=(if a=x then #1 else #0)" unfolding wu_def by (rule beta)
lemma wp_at [simp]: "a\<in>A \<Longrightarrow> wp(A,x,y)`a=x`a $+ y`a" unfolding wp_def by (rule beta)
lemma wm_at [simp]: "a\<in>A \<Longrightarrow> wm(A,x,y)`a=x`a $- y`a" unfolding wm_def by (rule beta)
lemma wd_at [simp]: "a\<in>A \<Longrightarrow> wd(A,x)`a=#2 $* x`a" unfolding wd_def by (rule beta)
lemma wh_at [simp]: "a\<in>A \<Longrightarrow> wh(A,x)`a=(x`a) zdiv #2" unfolding wh_def by (rule beta)

lemma wz_sup [simp]: "wsupp(A,wz(A))=0"
  unfolding wsupp_def by auto
lemma wu_sup: "x\<in>A \<Longrightarrow> wsupp(A,wu(A,x))={x}"
  unfolding wsupp_def by auto

lemma wz_ok [simp]: "wz(A)\<in>wordsZ(A)" unfolding wordsZ_def by (rule CollectI, unfold wz_def, simp, simp add: wz_def[symmetric])
lemma wu_ok: "x\<in>A \<Longrightarrow> wu(A,x)\<in>wordsZ(A)"
  unfolding wordsZ_def by (rule CollectI, subst wu_def, rule lam_type, simp, simp add: wu_sup)

lemma word_close2:
  fixes F :: "[i,i]\<Rightarrow>i"
  assumes x: "x\<in>wordsZ(A)" and y: "y\<in>wordsZ(A)"
    and t: "\<And>i. i\<in>A \<Longrightarrow> F(x`i,y`i)\<in>int" and z: "F(#0,#0)=#0"
  shows "(\<lambda>i\<in>A. F(x`i,y`i))\<in>wordsZ(A)"
proof -
  let ?f="\<lambda>i\<in>A. F(x`i,y`i)"
  have s: "wsupp(A,?f)\<subseteq>wsupp(A,x)\<union>wsupp(A,y)"
  proof (rule subsetI)
    fix i assume i: "i\<in>wsupp(A,?f)"
    have a: "i\<in>A" and e: "?f`i\<noteq>#0" using i unfolding wsupp_def by blast+
    show "i\<in>wsupp(A,x)\<union>wsupp(A,y)"
    proof (rule ccontr)
      assume n: "i\<notin>wsupp(A,x)\<union>wsupp(A,y)"
      have u: "x`i=#0" and v: "y`i=#0" using n a unfolding wsupp_def by blast+
      show False using e by (simp only: beta[OF a] u v z, simp)
    qed
  qed
  show ?thesis unfolding wordsZ_def
    by (rule CollectI, rule lam_type, rule t, assumption, rule subset_Finite[OF s Finite_Un[OF wsfin[OF x] wsfin[OF y]]])
qed

lemma wp_ok: "\<lbrakk>x\<in>wordsZ(A); y\<in>wordsZ(A)\<rbrakk> \<Longrightarrow> wp(A,x,y)\<in>wordsZ(A)"
  unfolding wp_def by (rule word_close2[where F="\<lambda>x y. x $+ y"], simp_all)

lemma wm_ok: "\<lbrakk>x\<in>wordsZ(A); y\<in>wordsZ(A)\<rbrakk> \<Longrightarrow> wm(A,x,y)\<in>wordsZ(A)"
  unfolding wm_def by (rule word_close2[where F="\<lambda>x y. x $- y"], simp_all)

lemma wd_ok: "x\<in>wordsZ(A) \<Longrightarrow> wd(A,x)\<in>wordsZ(A)"
  unfolding wd_def by (rule word_close2[where F="\<lambda>x y. #2 $* x" and y=x], simp_all)

lemma wh_ok: "x\<in>wordsZ(A) \<Longrightarrow> wh(A,x)\<in>wordsZ(A)"
  unfolding wh_def by (rule word_close2[where F="\<lambda>x y. x zdiv #2" and y=x], simp_all)

lemma word_eq:
  "\<lbrakk>x\<in>wordsZ(A); y\<in>wordsZ(A); \<And>i. i\<in>A \<Longrightarrow> x`i=y`i\<rbrakk> \<Longrightarrow> x=y"
  by (rule fun_extension, rule wfun, assumption, rule wfun, assumption, assumption)

lemma square_word:
  assumes x: "x\<in>wordsZ(A)"
  shows "wp(A,x,x)=wd(A,x)"
  by (rule word_eq[OF wp_ok[OF x x] wd_ok[OF x]], simp only: wp_at wd_at twice_integer)

lemma wp_double:
  assumes x: "x\<in>wordsZ(A)" and y: "y\<in>wordsZ(A)"
  shows "wd(A,wp(A,x,y))=wp(A,wd(A,x),wd(A,y))"
  by (rule word_eq[OF wd_ok[OF wp_ok[OF x y]] wp_ok[OF wd_ok[OF x] wd_ok[OF y]]], simp add: zadd_zmult_distrib2)

lemma wm_double:
  assumes x: "x\<in>wordsZ(A)" and y: "y\<in>wordsZ(A)"
  shows "wd(A,wm(A,x,y))=wm(A,wd(A,x),wd(A,y))"
  by (rule word_eq[OF wd_ok[OF wm_ok[OF x y]] wm_ok[OF wd_ok[OF x] wd_ok[OF y]]], simp add: zdiff_zmult_distrib2)

lemma wm_same:
  assumes x: "x\<in>wordsZ(A)" and y: "y\<in>wordsZ(A)"
  shows "wp(A,wm(A,x,y),y)=x"
proof (rule word_eq[OF wp_ok[OF wm_ok[OF x y] y] x])
  fix i assume i: "i\<in>A"
  show "wp(A,wm(A,x,y),y)`i=x`i" by (simp add: i zdiff_def zadd_assoc wentry[OF x i])
qed

definition zsub :: "[i,i]\<Rightarrow>o" where
  "zsub(A,H) \<equiv> H\<subseteq>wordsZ(A) \<and> wz(A)\<in>H \<and>
    (\<forall>x\<in>H. \<forall>y\<in>H. wp(A,x,y)\<in>H \<and> wm(A,x,y)\<in>H)"

definition zcoords :: "[i,i,i,i]\<Rightarrow>o" where
  "zcoords(A,H,B,f) \<equiv> f\<in>bij(H,wordsZ(B)) \<and>
    (\<forall>x\<in>H. \<forall>y\<in>H. f`wp(A,x,y)=wp(B,f`x,f`y))"

definition NS_ab where
  "NS_ab \<equiv> \<forall>A H. zsub(A,H) \<longrightarrow> (\<exists>B f. zcoords(A,H,B,f))"

lemma zs_word: "\<lbrakk>zsub(A,H); x\<in>H\<rbrakk> \<Longrightarrow> x\<in>wordsZ(A)" unfolding zsub_def by blast
lemma zs_zero: "zsub(A,H) \<Longrightarrow> wz(A)\<in>H" unfolding zsub_def by blast
lemma zs_plus: "\<lbrakk>zsub(A,H); x\<in>H; y\<in>H\<rbrakk> \<Longrightarrow> wp(A,x,y)\<in>H" unfolding zsub_def by blast
lemma zs_minus: "\<lbrakk>zsub(A,H); x\<in>H; y\<in>H\<rbrakk> \<Longrightarrow> wm(A,x,y)\<in>H" unfolding zsub_def by blast
lemma zs_double: "\<lbrakk>zsub(A,H); x\<in>H\<rbrakk> \<Longrightarrow> wd(A,x)\<in>H"
  by (subst square_word[symmetric], rule zs_word, assumption+, rule zs_plus, assumption+)
lemma zc_bij: "zcoords(A,H,B,f) \<Longrightarrow> f\<in>bij(H,wordsZ(B))" unfolding zcoords_def by blast
lemma zc_inj: "zcoords(A,H,B,f) \<Longrightarrow> f\<in>inj(H,wordsZ(B))" by (rule bij_is_inj, rule zc_bij, assumption)
lemma zc_val: "\<lbrakk>zcoords(A,H,B,f); x\<in>H\<rbrakk> \<Longrightarrow> f`x\<in>wordsZ(B)"
  by (rule apply_type, rule inj_is_fun, rule zc_inj, assumption+)
lemma zc_plus: "\<lbrakk>zcoords(A,H,B,f); x\<in>H; y\<in>H\<rbrakk> \<Longrightarrow> f`wp(A,x,y)=wp(B,f`x,f`y)"
  unfolding zcoords_def by blast
lemma zc_hits:
  "\<lbrakk>zcoords(A,H,B,f); y\<in>wordsZ(B)\<rbrakk> \<Longrightarrow> \<exists>x\<in>H. f`x=y"
  unfolding zcoords_def bij_def surj_def by blast

lemma zc_double:
  assumes h: "zsub(A,H)" and f: "zcoords(A,H,B,f)" and x: "x\<in>H"
  shows "f`wd(A,x)=wd(B,f`x)"
  using zc_plus[OF f x x] by (simp only: square_word[OF zs_word[OF h x]] square_word[OF zc_val[OF f x]])

lemma zc_minus:
  assumes h: "zsub(A,H)" and f: "zcoords(A,H,B,f)" and x: "x\<in>H" and y: "y\<in>H"
  shows "f`wm(A,x,y)=wm(B,f`x,f`y)"
proof -
  note s=zs_word[OF h]
  note v=zc_val[OF f]
  have e: "wp(B,f`wm(A,x,y),f`y)=f`x"
    by (simp only: zc_plus[OF f zs_minus[OF h x y] y, symmetric] wm_same[OF s[OF x] s[OF y]])
  show ?thesis
  proof (rule word_eq[OF v[OF zs_minus[OF h x y]] wm_ok[OF v[OF x] v[OF y]]])
    fix b assume b: "b\<in>B"
    have u: "wp(B,f`wm(A,x,y),f`y)`b=(f`x)`b" by (simp only: e)
    have a: "(f`wm(A,x,y))`b\<in>int" by (rule wentry[OF v[OF zs_minus[OF h x y]] b])
    show "(f`wm(A,x,y))`b=wm(B,f`x,f`y)`b"
      by (subst wm_at[OF b], subst u[symmetric], simp add: b zdiff_def zadd_assoc a)
  qed
qed

end
