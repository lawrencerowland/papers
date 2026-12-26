theory Block_Sums
 imports Integer_Words
begin

section \<open>Finite integer sums, with arbitrary sets of addresses\<close>

definition isum :: "[i,i\<Rightarrow>i]\<Rightarrow>i" where
  "isum(X,h) \<equiv> tally(X,#0,\<lambda>x z. h(x) $+ z)"

lemma isum_zero [simp]: "isum(0,h)=#0" by (simp add: isum_def)
lemma isum_add:
  "\<lbrakk>Finite(X); x\<notin>X\<rbrakk> \<Longrightarrow> isum(cons(x,X),h)=h(x) $+ isum(X,h)"
  unfolding isum_def by (rule tally_step, assumption+, rule zadd_left_commute)

lemma isum_type: "Finite(X) \<Longrightarrow> isum(X,h)\<in>int"
  by (induct rule: Finite_induct) (simp_all add: isum_add)

lemma isum_one: "h(x)\<in>int \<Longrightarrow> isum({x},h)=h(x)" by (simp add: isum_add)

lemma isum_pad:
  assumes f: "Finite(Y)" and s: "X\<subseteq>Y" and z: "\<And>x. \<lbrakk>x\<in>Y; x\<notin>X\<rbrakk> \<Longrightarrow> h(x)=#0"
  shows "isum(Y,h)=isum(X,h)"
  using f s z
proof (induct Y arbitrary: X rule: Finite_induct)
  case 0
  then have "X=0" by blast
  then show ?case by simp
next
  case (cons y Y)
  have e: "isum(cons(y,Y),h)=h(y) $+ isum(Y,h)" by (rule isum_add[OF cons.hyps(1,2)])
  show ?case
  proof (cases "y\<in>X")
    case True
    have s: "X-{y}\<subseteq>Y" using cons.prems(1) by blast
    have f: "Finite(X-{y})" by (rule subset_Finite[OF s cons.hyps(1)])
    have i: "isum(Y,h)=isum(X-{y},h)" by (rule cons.hyps(3)[OF s], rule cons.prems(2), blast, use cons.hyps(2) in blast)
    have k: "y\<notin>X-{y}" by blast
    have a: "isum(cons(y,X-{y}),h)=h(y) $+ isum(X-{y},h)" by (rule isum_add[OF f k])
    show ?thesis by (simp only: e i a[symmetric], simp add: True cons_Diff)
  next
    case False
    have s: "X\<subseteq>Y" using cons.prems(1) False by blast
    have i: "isum(Y,h)=isum(X,h)" by (rule cons.hyps(3)[OF s], rule cons.prems(2), blast, assumption)
    have a: "h(y)=#0" by (rule cons.prems(2), blast, rule False)
    show ?thesis by (simp only: e a, simp add: isum_type[OF cons.hyps(1)] i[symmetric])
  qed
qed

lemma isum_plus:
  assumes f: "Finite(X)" and p: "\<And>x. x\<in>X \<Longrightarrow> h(x)=a(x) $+ b(x)"
  shows "isum(X,h)=isum(X,a) $+ isum(X,b)"
  using f p
proof (induct X rule: Finite_induct)
  case 0
  show ?case by simp
next
  case (cons x X)
  have e: "h(x)=a(x) $+ b(x)" by (rule cons.prems, simp)
  have i: "isum(X,h)=isum(X,a) $+ isum(X,b)" by (rule cons.hyps(3), rule cons.prems, simp)
  show ?case by (simp only: isum_add[OF cons.hyps(1,2)] e i, simp add: zadd_ac)
qed

lemma isum_minus:
  assumes f: "Finite(X)" and p: "\<And>x. x\<in>X \<Longrightarrow> h(x)=a(x) $- b(x)"
  shows "isum(X,h)=isum(X,a) $- isum(X,b)"
  using f p
proof (induct X rule: Finite_induct)
  case 0
  show ?case by simp
next
  case (cons x X)
  have e: "h(x)=a(x) $- b(x)" by (rule cons.prems, simp)
  have i: "isum(X,h)=isum(X,a) $- isum(X,b)" by (rule cons.hyps(3), rule cons.prems, simp)
  show ?case by (simp only: isum_add[OF cons.hyps(1,2)] e i, simp add: zdiff_def zadd_ac)
qed

definition block_total :: "[i,i,i]\<Rightarrow>i" where
  "block_total(X,w,C) \<equiv> isum(wsupp(X,w)\<inter>C,\<lambda>i. w`i)"

lemma bt_type:
  "w\<in>wordsZ(X) \<Longrightarrow> block_total(X,w,C)\<in>int"
  unfolding block_total_def by (rule isum_type, rule Fin_into_Finite, rule Fin_IntI1, rule wsFin, assumption)

lemma bt_large:
  assumes f: "S\<in>Fin(X)" and s: "wsupp(X,w)\<subseteq>S"
  shows "isum(S\<inter>C,\<lambda>i. w`i)=block_total(X,w,C)"
  unfolding block_total_def
proof (rule isum_pad[OF Fin_into_Finite[OF Fin_IntI1[OF f]]])
  show "wsupp(X,w)\<inter>C\<subseteq>S\<inter>C" using s by blast
next
  fix i assume i: "i\<in>S\<inter>C" and d: "i\<notin>wsupp(X,w)\<inter>C"
  show "w`i=#0" by (rule wsoutside[where A=X], use i FinD[OF f] in blast, use i d in blast)
qed

lemma bt_zero [simp]: "block_total(X,wz(X),C)=#0" by (simp add: block_total_def)

lemma bt_unit:
  assumes x: "x\<in>X"
  shows "block_total(X,wu(X,x),C)=(if x\<in>C then #1 else #0)"
proof (cases "x\<in>C")
  case True
  have q: "{x}\<inter>C={x}" using True by blast
  show ?thesis by (simp add: block_total_def wu_sup[OF x] q isum_add True x)
next
  case False
  have q: "{x}\<inter>C=0" using False by blast
  show ?thesis by (simp add: block_total_def wu_sup[OF x] q False)
qed

lemma bt_add_sub:
  assumes x: "x\<in>wordsZ(X)" and y: "y\<in>wordsZ(X)"
  shows "block_total(X,wp(X,x,y),C)=block_total(X,x,C) $+ block_total(X,y,C)"
    and "block_total(X,wm(X,x,y),C)=block_total(X,x,C) $- block_total(X,y,C)"
proof -
  let ?S = "wsupp(X,x) \<union> wsupp(X,y) \<union> wsupp(X,wp(X,x,y)) \<union> wsupp(X,wm(X,x,y))"
  have s: "?S\<in>Fin(X)" by (simp only: Fin_UnI wsFin[OF x] wsFin[OF y] wsFin[OF wp_ok[OF x y]] wsFin[OF wm_ok[OF x y]])
  note f=Fin_into_Finite[OF Fin_IntI1[OF s, of C]]
  have a: "wsupp(X,x)\<subseteq>?S" and b: "wsupp(X,y)\<subseteq>?S" and c: "wsupp(X,wp(X,x,y))\<subseteq>?S"
      and d: "wsupp(X,wm(X,x,y))\<subseteq>?S" by blast+
  have e: "isum(?S\<inter>C,\<lambda>i. wp(X,x,y)`i)=isum(?S\<inter>C,\<lambda>i. x`i) $+ isum(?S\<inter>C,\<lambda>i. y`i)"
    by (rule isum_plus[OF f], rule wp_at, use FinD[OF s] in blast)
  show "block_total(X,wp(X,x,y),C)=block_total(X,x,C) $+ block_total(X,y,C)"
    using e by (simp only: bt_large[OF s a] bt_large[OF s b] bt_large[OF s c])
  have g: "isum(?S\<inter>C,\<lambda>i. wm(X,x,y)`i)=isum(?S\<inter>C,\<lambda>i. x`i) $- isum(?S\<inter>C,\<lambda>i. y`i)"
    by (rule isum_minus[OF f], rule wm_at, use FinD[OF s] in blast)
  show "block_total(X,wm(X,x,y),C)=block_total(X,x,C) $- block_total(X,y,C)"
    using g by (simp only: bt_large[OF s a] bt_large[OF s b] bt_large[OF s d])
qed

lemma bt_twice:
  assumes w: "w\<in>wordsZ(X)"
  shows "block_total(X,wd(X,w),C)=#2 $* block_total(X,w,C)"
  by (simp only: square_word[OF w, symmetric] bt_add_sub(1)[OF w w] twice_integer)

end
