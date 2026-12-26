theory Rounding
 imports Integer_Words
begin

section \<open>Halving in the basis of a subgroup\<close>

text \<open>On any free abelian group the coordinatewise floor of half the
coefficients is equivariant for translations by doubles. The map is
generally not a homomorphism. The only coordinates rounded in this
proof are the integer coordinates in the subgroup basis.\<close>

lemma floor_shift:
  assumes y: "y\<in>int"
  shows "(x $+ #2 $* y) zdiv #2 = (x zdiv #2) $+ y"
  by (subst zdiv_zadd1_eq, simp add: y)

lemma half_shift:
  assumes x: "x\<in>wordsZ(B)" and y: "y\<in>wordsZ(B)"
  shows "wh(B,wp(B,x,wd(B,y)))=wp(B,wh(B,x),y)"
proof (rule word_eq[OF wh_ok[OF wp_ok[OF x wd_ok[OF y]]] wp_ok[OF wh_ok[OF x] y]])
  fix i assume i: "i\<in>B"
  show "wh(B,wp(B,x,wd(B,y)))`i=wp(B,wh(B,x),y)`i"
    by (simp only: wh_at[OF i] wp_at[OF i] wd_at[OF i] floor_shift[OF wentry[OF y i]])
qed

definition round_in :: "[i,i,i]\<Rightarrow>i" where
  "round_in(B,f,h) \<equiv> converse(f)`wh(B,f`h)"

lemma round_type:
  assumes f: "zcoords(A,H,B,f)" and h: "h\<in>H"
  shows "round_in(B,f,h)\<in>H"
  unfolding round_in_def
  by (rule apply_type[OF inj_is_fun[OF bij_is_inj[OF bij_converse_bij[OF zc_bij[OF f]]]] wh_ok[OF zc_val[OF f h]]])

lemma round_word:
  assumes f: "zcoords(A,H,B,f)" and h: "h\<in>H"
  shows "f`round_in(B,f,h)=wh(B,f`h)"
  unfolding round_in_def by (rule right_inverse_bij[OF zc_bij[OF f] wh_ok[OF zc_val[OF f h]]])

theorem round_translate:
  assumes z: "zsub(A,H)" and f: "zcoords(A,H,B,f)" and h: "h\<in>H" and k: "k\<in>H"
  shows "round_in(B,f,wp(A,h,wd(A,k)))=wp(A,round_in(B,f,h),k)"
proof -
  note d=zs_double[OF z k]
  note t=zs_plus[OF z h d]
  note l=round_type[OF f t]
  note r=zs_plus[OF z round_type[OF f h] k]
  show ?thesis by (rule inj_apply_equality[OF zc_inj[OF f] _ l r],
    simp only: round_word[OF f t] zc_plus[OF f h d] zc_double[OF z f k]
    zc_plus[OF f round_type[OF f h] k] round_word[OF f h] half_shift[OF zc_val[OF f h] zc_val[OF f k]])
qed

section \<open>A representative for every coset when the subgroup contains the doubles\<close>

definition remainder_at :: "[i,i,i,i]\<Rightarrow>i" where
  "remainder_at(A,B,f,x) \<equiv> wm(A,x,round_in(B,f,wd(A,x)))"

lemma wp_flip:
  assumes x: "x\<in>wordsZ(A)" and y: "y\<in>wordsZ(A)"
  shows "wp(A,x,y)=wp(A,y,x)"
  by (rule word_eq[OF wp_ok[OF x y] wp_ok[OF y x]], simp add: zadd_commute)

lemma shift_difference:
  assumes x: "x\<in>wordsZ(A)" and y: "y\<in>wordsZ(A)" and k: "k\<in>wordsZ(A)"
  shows "wm(A,wp(A,x,k),wp(A,y,k))=wm(A,x,y)"
  by (rule word_eq[OF wm_ok[OF wp_ok[OF x k] wp_ok[OF y k]] wm_ok[OF x y]], simp add: zdiff_def zminus_zadd_distrib zadd_ac)

lemma remainder_shift:
  assumes z: "zsub(A,H)" and f: "zcoords(A,H,B,f)"
    and x: "x\<in>wordsZ(A)" and d: "wd(A,x)\<in>H" and k: "k\<in>H"
  shows "remainder_at(A,B,f,wp(A,x,k))=remainder_at(A,B,f,x)"
  unfolding remainder_at_def by (simp only: wp_double[OF x zs_word[OF z k]]
     round_translate[OF z f d k] shift_difference[OF x zs_word[OF z round_type[OF f d]] zs_word[OF z k]])

theorem same_remainder:
  assumes z: "zsub(A,H)" and f: "zcoords(A,H,B,f)"
    and x: "x\<in>wordsZ(A)" and y: "y\<in>wordsZ(A)" and d: "wd(A,y)\<in>H" and h: "wm(A,x,y)\<in>H"
  shows "remainder_at(A,B,f,x)=remainder_at(A,B,f,y)"
proof -
  have e: "wp(A,y,wm(A,x,y))=x" by (rule trans[OF wp_flip[OF y wm_ok[OF x y]] wm_same[OF x y]])
  show ?thesis using remainder_shift[OF z f y d h] by (simp only: e)
qed

theorem remainder_member:
  assumes z: "zsub(A,H)" and f: "zcoords(A,H,B,f)" and x: "x\<in>wordsZ(A)" and d: "wd(A,x)\<in>H"
  shows "remainder_at(A,B,f,x)\<in>wordsZ(A)" "wm(A,x,remainder_at(A,B,f,x))\<in>H"
proof -
  let ?y="round_in(B,f,wd(A,x))"
  note k=round_type[OF f d]
  note y=zs_word[OF z k]
  have r: "remainder_at(A,B,f,x)\<in>wordsZ(A)" unfolding remainder_at_def by (rule wm_ok[OF x y])
  show "remainder_at(A,B,f,x)\<in>wordsZ(A)" by (rule r)
  have a: "wm(A,x,remainder_at(A,B,f,x))=?y"
  proof (rule word_eq[OF wm_ok[OF x r] y])
    fix i assume i: "i\<in>A"
    show "wm(A,x,remainder_at(A,B,f,x))`i=?y`i"
      unfolding remainder_at_def by (simp add: i zdiff_def zminus_zadd_distrib zadd_ac wentry[OF y i])
  qed
  show "wm(A,x,remainder_at(A,B,f,x))\<in>H" by (simp only: a k)
qed

end
