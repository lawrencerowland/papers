theory Finite_Tally
 imports ZF
begin

section \<open>A choice-free finite fold for commuting operations\<close>

text \<open>The table need only satisfy its equations on subsets of X. Its
other values are irrelevant. Finite induction gives existence. Only the
common value at X is used in the definition of tally.\<close>

definition tally_ok :: "[i,i,[i,i]\<Rightarrow>i,i]\<Rightarrow>o" where
  "tally_ok(X,e,T,g) \<equiv> g`0=e \<and>
     (\<forall>x\<in>X. \<forall>s\<in>Pow(X). x\<notin>s \<longrightarrow> g`cons(x,s)=T(x,g`s))"

definition tally :: "[i,i,[i,i]\<Rightarrow>i]\<Rightarrow>i" where
  "tally(X,e,T) \<equiv> (THE z. \<exists>g. tally_ok(X,e,T,g) \<and> g`X=z)"

lemma tok_empty: "tally_ok(X,e,T,g) \<Longrightarrow> g`0=e"
  unfolding tally_ok_def by blast

lemma tok_ins:
  "\<lbrakk>tally_ok(X,e,T,g); a\<in>X; s\<subseteq>X; a\<notin>s\<rbrakk> \<Longrightarrow> g`cons(a,s)=T(a,g`s)"
  unfolding tally_ok_def by blast

lemma tok_sub:
  "\<lbrakk>tally_ok(X,e,T,g); Y\<subseteq>X\<rbrakk> \<Longrightarrow> tally_ok(Y,e,T,g)"
  unfolding tally_ok_def by blast

lemma tok_exists:
  fixes T :: "[i,i]\<Rightarrow>i"
  assumes fin: "Finite(X)" and c: "\<And>x y z. \<lbrakk>x\<in>X; y\<in>X\<rbrakk> \<Longrightarrow> T(x,T(y,z))=T(y,T(x,z))"
  shows "\<exists>g. tally_ok(X,e,T,g)"
  using fin c
proof (induct X rule: Finite_induct)
  case 0
  show ?case by (rule exI[where x="\<lambda>s\<in>Pow(0). e"], simp add: tally_ok_def)
next
  case (cons a Y)
  have ay: "a\<notin>Y" using cons.hyps by blast
  obtain g where g: "tally_ok(Y,e,T,g)"
    using cons.hyps(3) cons.prems by blast
  let ?X = "cons(a,Y)"
  let ?G = "\<lambda>s\<in>Pow(?X). if a\<in>s then T(a,g`(s-{a})) else g`s"
  show ?case
  proof (rule exI[where x="?G"], unfold tally_ok_def, intro conjI ballI impI)
    show "?G`0=e" by (simp add: tok_empty[OF g])
  next
    fix x s assume x: "x\<in>?X" and s: "s\<in>Pow(?X)" and xs: "x\<notin>s"
    have cs: "cons(x,s)\<in>Pow(?X)" using x s by blast
    show "?G`cons(x,s)=T(x,?G`s)"
    proof (cases "a=x")
      case True
      have eq: "cons(x,s)-{a}=s" using True xs by blast
      show ?thesis by (simp only: beta[OF cs] beta[OF s] eq, simp add: True xs)
    next
      case False
      have y: "x\<in>Y" using False x by blast
      have un: "cons(x,s)-{a}=cons(x,s-{a})" using False by blast
      have u: "s-{a}\<subseteq>Y" using s by blast
      have step: "g`cons(x,s-{a})=T(x,g`(s-{a}))" by (rule tok_ins[OF g y u], use xs in blast)
      have comm: "T(a,T(x,g`(s-{a})))=T(x,T(a,g`(s-{a})))"
        by (rule cons.prems, simp, rule x)
      show ?thesis
      proof (cases "a\<in>s")
        case True
        then show ?thesis by (simp only: beta[OF cs] beta[OF s] un step comm, simp add: True)
      next
        case no: False
        have k: "g`cons(x,s)=T(x,g`s)" by (rule tok_ins[OF g y _ xs], use s no in blast)
        show ?thesis by (simp only: beta[OF cs] beta[OF s] k, simp add: no False)
      qed
    qed
  qed
qed

lemma tok_equal:
  assumes fin: "Finite(X)" and g: "tally_ok(X,e,T,g)" and h: "tally_ok(X,e,T,h)"
  shows "g`X=h`X"
  using fin g h
proof (induct X rule: Finite_induct)
  case 0
  then show ?case by (simp add: tally_ok_def)
next
  case (cons a Y)
  have a: "a\<in>cons(a,Y)" and y: "Y\<subseteq>cons(a,Y)" by auto
  have e: "g`Y=h`Y" by (rule cons.hyps(3), rule tok_sub[OF cons.prems(1) y], rule tok_sub[OF cons.prems(2) y])
  show ?case by (simp only: tok_ins[OF cons.prems(1) a y cons.hyps(2)]
        tok_ins[OF cons.prems(2) a y cons.hyps(2)] e)
qed

lemma tally_value:
  assumes f: "Finite(X)" and g: "tally_ok(X,e,T,g)"
  shows "tally(X,e,T)=g`X"
  unfolding tally_def
  by (rule the_equality, use g in blast, use tok_equal[OF f _ g] in blast)

lemma tally_empty [simp]: "tally(0,e,T)=e"
proof -
  have t: "tally_ok(0,e,T,\<lambda>s\<in>Pow(0). e)" by (simp add: tally_ok_def)
  show ?thesis by (simp only: tally_value[OF Finite_0 t] tok_empty[OF t])
qed

lemma tally_step:
  fixes T :: "[i,i]\<Rightarrow>i"
  assumes fin: "Finite(X)" and new: "a\<notin>X"
    and c: "\<And>x y z. \<lbrakk>x\<in>cons(a,X); y\<in>cons(a,X)\<rbrakk> \<Longrightarrow> T(x,T(y,z))=T(y,T(x,z))"
  shows "tally(cons(a,X),e,T)=T(a,tally(X,e,T))"
proof -
  have f: "Finite(cons(a,X))" using fin by simp
  obtain g where g: "tally_ok(cons(a,X),e,T,g)" using tok_exists[where e=e and T=T, OF f c] by blast
  have a: "a\<in>cons(a,X)" and s: "X\<subseteq>cons(a,X)" by auto
  show ?thesis by (simp only: tally_value[OF f g] tally_value[OF fin tok_sub[OF g s]] tok_ins[OF g a s new])
qed

end
