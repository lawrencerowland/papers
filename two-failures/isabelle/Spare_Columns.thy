section \<open>A simultaneous permutation of unused columns\<close>
theory Spare_Columns imports ZF
begin

text \<open>U contains every column number occurring in a condition, across
  all moving rows. A supply of fresh numbers suffices for one explicit
  permutation. No enumeration of the rows to be moved is required.\<close>

definition exchange :: "[i,i,i]\<Rightarrow>i" where
  "exchange(U,f,j) \<equiv> if j\<in>U then f`j
    else if j\<in>range(f) then converse(f)`j else j"

lemma exchange_involution:
  assumes f: "f\<in>inj(U,J-U)" and u: "U\<subseteq>J" and j: "j\<in>J"
  shows "exchange(U,f,j)\<in>J \<and> exchange(U,f,exchange(U,f,j))=j"
proof (cases "j\<in>U")
  case True
  have a: "f`j\<in>J-U" by (rule apply_type[OF inj_is_fun[OF f] True])
  have b: "f`j\<in>range(f)" by (rule apply_type[OF inj_is_fun[OF inj_inj_range[OF f]] True])
  have c: "f`j\<notin>U" using a by blast
  show ?thesis using a by (simp add: exchange_def True c b left_inverse[OF f True])
next
  case False note v=False
  show ?thesis
  proof (cases "j\<in>range(f)")
    case True
    have t: "converse(f)`j\<in>U" by (rule apply_type[OF inj_converse_fun[OF f] True])
    have a: "converse(f)`j\<in>J" using u t by blast
    show ?thesis by (simp add: exchange_def v True t a right_inverse[OF f True])
  next
    case False show ?thesis by (simp add: exchange_def v False j)
  qed
qed

theorem spare_permutation:
  assumes f: "f\<in>inj(U,J-U)" and u: "U\<subseteq>J"
  shows "\<exists>t\<in>bij(J,J). \<forall>j\<in>U. t`j\<notin>U"
proof -
  let ?T = "\<lambda>j. exchange(U,f,j)"
  let ?t = "\<lambda>j\<in>J. ?T(j)"
  note a = exchange_involution[OF f u]
  have t: "?t\<in>J->J" by (rule lam_type, rule conjunct1[OF a], assumption)
  have i: "?t\<in>inj(J,J)"
    by (rule f_imp_injective[where d="?T", OF t], intro ballI, simp add: conjunct2[OF a])
  have s: "?t\<in>surj(J,J)"
  proof (unfold surj_def, rule CollectI[OF t], rule ballI)
    fix j assume j: "j\<in>J"
    show "\<exists>k\<in>J. ?t`k=j"
      by (rule bexI[OF _ conjunct1[OF a[OF j]]], simp add: conjunct1[OF a[OF j]] conjunct2[OF a[OF j]])
  qed
  have b: "?t\<in>bij(J,J)" using i s unfolding bij_def by blast
  show ?thesis
  proof (rule bexI[OF _ b], rule ballI)
    fix j assume j: "j\<in>U"
    have m: "j\<in>J" using j u by blast
    have n: "f`j\<notin>U" using apply_type[OF inj_is_fun[OF f] j] by blast
    show "?t`j\<notin>U" by (simp add: m exchange_def j n)
  qed
qed

text \<open>An address is a row and a column paired with a bit position.
  The same proof transports a fixed assignment of whole partial
  strings, by using those partial strings as values instead.\<close>

definition shifted :: "[i,i,i,i]\<Rightarrow>i" where
  "shifted(E,r,t,a) \<equiv>
    if fst(fst(a))\<in>E then a
    else \<langle>\<langle>r`fst(fst(a)),t`snd(fst(a))\<rangle>,snd(a)\<rangle>"

lemma shifted_overlap:
  assumes a: "a\<in>(I\<times>U)\<times>B" and h: "\<forall>j\<in>U. t`j\<notin>U"
    and c: "shifted(E,r,t,a)\<in>(I\<times>U)\<times>B"
  shows "shifted(E,r,t,a)=a"
proof (cases "fst(fst(a))\<in>E")
  case True show ?thesis by (simp add: shifted_def True)
next
  case False
  have s: "snd(fst(a))\<in>U" using a by auto
  have n: "t`snd(fst(a))\<notin>U" by (rule bspec[OF h s])
  show ?thesis using c by (simp add: shifted_def False n)
qed

lemma shifted_inj:
  assumes a: "a\<in>(I\<times>U)\<times>B" and b: "b\<in>(I\<times>U)\<times>B"
    and u: "U\<subseteq>J" and r: "r\<in>bij(I,I)" and t: "t\<in>bij(J,J)"
    and h: "\<forall>j\<in>U. t`j\<notin>U" and c: "shifted(E,r,t,a)=shifted(E,r,t,b)"
  shows "a=b"
proof (cases "shifted(E,r,t,a)\<in>(I\<times>U)\<times>B")
  case True
  have v: "shifted(E,r,t,b)\<in>(I\<times>U)\<times>B" using True c by simp
  show ?thesis by (rule trans[OF sym[OF shifted_overlap[OF a h True]] trans[OF c shifted_overlap[OF b h v]]])
next
  case False
  obtain i j k where x: "i\<in>I" "j\<in>U" "a=\<langle>\<langle>i,j\<rangle>,k\<rangle>" using a by auto
  obtain l m n where y: "l\<in>I" "m\<in>U" "b=\<langle>\<langle>l,m\<rangle>,n\<rangle>" using b by auto
  have z: "i\<notin>E" using a False by (auto simp add: shifted_def x)
  have m: "shifted(E,r,t,b)\<notin>(I\<times>U)\<times>B" using False c by simp
  have w: "l\<notin>E" using b m by (auto simp add: shifted_def y)
  have e: "r`i=r`l" "t`j=t`m" "k=n" using c by (auto simp add: shifted_def x y z w)
  have p: "i=l" by (rule inj_apply_equality[OF bij_is_inj[OF r] e(1) x(1) y(1)])
  have q: "j=m" by (rule inj_apply_equality[OF bij_is_inj[OF t] e(2) subsetD[OF u x(2)] subsetD[OF u y(2)]])
  show ?thesis by (simp add: x y e(3) p q)
qed

definition shifted_assignment :: "[i,i,i,i]\<Rightarrow>i" where
  "shifted_assignment(E,r,t,p) \<equiv> {\<langle>shifted(E,r,t,fst(z)),snd(z)\<rangle>. z\<in>p}"

lemma shiftedD:
  assumes m: "\<langle>x,y\<rangle>\<in>shifted_assignment(E,r,t,p)" and d: "p\<subseteq>A\<times>V"
  shows "\<exists>a\<in>A. \<langle>a,y\<rangle>\<in>p \<and> x=shifted(E,r,t,a)"
proof -
  obtain z where z: "z\<in>p" "\<langle>x,y\<rangle>=\<langle>shifted(E,r,t,fst(z)),snd(z)\<rangle>" using m unfolding shifted_assignment_def by auto
  obtain a b where v: "a\<in>A" "z=\<langle>a,b\<rangle>" using subsetD[OF d z(1)] by auto
  show ?thesis by (rule bexI[OF _ v(1)], use z in \<open>auto simp add: v(2)\<close>)
qed

theorem spare_overlap:
  assumes p: "function(p)" and d: "p\<subseteq>((I\<times>U)\<times>B)\<times>V"
    and u: "U\<subseteq>J" and f: "f\<in>inj(U,J-U)" and r: "r\<in>bij(I,I)"
  shows "\<exists>t\<in>bij(J,J). (\<forall>j\<in>U. t`j\<notin>U) \<and>
      function(p\<union>shifted_assignment(E,r,t,p))"
proof -
  let ?A = "(I\<times>U)\<times>B"
  obtain t where t: "t\<in>bij(J,J)" and h: "\<forall>j\<in>U. t`j\<notin>U" using spare_permutation[OF f u] by blast
  let ?s = "\<lambda>a. shifted(E,r,t,a)"
  let ?q = "shifted_assignment(E,r,t,p)"
  have c: "\<And>x y z. \<lbrakk>\<langle>x,y\<rangle>\<in>p; \<langle>x,z\<rangle>\<in>?q\<rbrakk> \<Longrightarrow> y=z"
  proof -
    fix x y z assume a: "\<langle>x,y\<rangle>\<in>p" and b: "\<langle>x,z\<rangle>\<in>?q"
    have x: "x\<in>?A" using subsetD[OF d a] by simp
    obtain v where v: "v\<in>?A" "\<langle>v,z\<rangle>\<in>p" "x=?s(v)" using shiftedD[OF b d] by blast
    have i: "?s(v)\<in>?A" using x v(3) by simp
    have j: "x=v" by (rule trans[OF v(3) shifted_overlap[OF v(1) h i]])
    have w: "\<langle>x,z\<rangle>\<in>p" using j v(2) by simp
    show "y=z" using p a w unfolding function_def by blast
  qed
  have q: "function(?q)"
  proof (rule functionI)
    fix x y z assume a: "\<langle>x,y\<rangle>\<in>?q" and b: "\<langle>x,z\<rangle>\<in>?q"
    obtain v where v: "v\<in>?A" "\<langle>v,y\<rangle>\<in>p" "x=?s(v)" using shiftedD[OF a d] by blast
    obtain w where w: "w\<in>?A" "\<langle>w,z\<rangle>\<in>p" "x=?s(w)" using shiftedD[OF b d] by blast
    have e: "?s(v)=?s(w)" by (rule trans[OF sym[OF v(3)] w(3)])
    have g: "v=w" by (rule shifted_inj[OF v(1) w(1) u r t h e])
    have s: "\<langle>w,y\<rangle>\<in>p" using v(2) g by simp
    show "y=z" using p s w(2) unfolding function_def by blast
  qed
  show ?thesis by (rule bexI[OF _ t], rule conjI[OF h], use p q c in \<open>unfold function_def, blast\<close>)
qed

end
