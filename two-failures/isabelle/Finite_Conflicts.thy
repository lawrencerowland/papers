section \<open>A finite collection suffices against lists of a fixed size\<close>
theory Finite_Conflicts imports Finite_Refinements Collect_Lists
begin

text \<open>A restriction is a finite set of forbidden tokens. A finite
  offer answers it when their intersection is empty. The induction
  keeps the original offers, and works even if their sizes vary.\<close>

definition answers_size :: "[i,i,i]\<Rightarrow>o" where
  "answers_size(n,D,F) \<equiv> \<forall>T. T\<approx>n \<longrightarrow> (\<exists>d\<in>D. d\<inter>T=0) \<longrightarrow> (\<exists>d\<in>F. d\<inter>T=0)"

theorem finite_replies:
  assumes n: "n\<in>nat" and s: "\<forall>d\<in>D. Finite(d)"
  shows "\<exists>F\<in>Fin(D). answers_size(n,D,F)"
using n s
proof (induct n arbitrary: D)
  case 0
  show ?case
  proof (cases "D=0")
    case True show ?thesis by (rule bexI[where x=0], simp_all add: answers_size_def True)
  next
    case False then obtain d where d: "d\<in>D" by blast
    have f: "{d}\<in>Fin(D)" by (simp add: d)
    show ?thesis by (rule bexI[OF _ f], simp add: answers_size_def eqpoll_0_iff)
  qed
next
  case (succ n)
  show ?case
  proof (cases "D=0")
    case True show ?thesis by (rule bexI[where x=0], simp_all add: answers_size_def True)
  next
    case False then obtain a where a: "a\<in>D" by blast
    let ?D = "\<lambda>x. {d\<in>D. x\<notin>d}"
    let ?R = "\<lambda>x F. F\<in>Fin(?D(x)) \<and> answers_size(n,?D(x),F)"
    have ra: "Finite(a)" by (rule bspec[OF succ.prems a])
    have rs: "\<forall>x\<in>a. \<exists>F\<in>Fin(D). ?R(x,F)"
    proof (rule ballI)
      fix x assume x: "x\<in>a"
      have s: "\<forall>d\<in>?D(x). Finite(d)" using succ.prems by blast
      obtain F where f: "F\<in>Fin(?D(x))" "answers_size(n,?D(x),F)" using succ.hyps(2)[OF s] by blast
      have z: "F\<in>Fin(D)" by (rule subsetD[OF Fin_mono[OF Collect_subset] f(1)])
      show "\<exists>F\<in>Fin(D). ?R(x,F)" by (rule bexI[OF _ z], rule conjI[OF f])
    qed
    obtain L where l: "L\<in>Fin(Fin(D))" "\<forall>x\<in>a. \<exists>F\<in>L. ?R(x,F)"
      using finite_representatives[where R="?R", OF ra rs] by blast
    have v: "cons(a,\<Union>L)\<in>Fin(D)" by (rule Fin.consI[OF a Fin_UnionI[OF l(1)]])
    show ?thesis
    proof (rule bexI[OF _ v], unfold answers_size_def, intro allI impI)
      fix T assume t: "T\<approx>succ(n)" and p: "\<exists>d\<in>D. d\<inter>T=0"
      show "\<exists>d\<in>cons(a,\<Union>L). d\<inter>T=0"
      proof (cases "a\<inter>T=0")
        case True show ?thesis by (rule bexI[where x=a], simp_all add: True)
      next
        case False
        then obtain x where x: "x\<in>a" "x\<in>T" by blast
        obtain F where f: "F\<in>L" "F\<in>Fin(?D(x))" "answers_size(n,?D(x),F)" using bspec[OF l(2) x(1)] by blast
        have e: "T-{x}\<approx>n" by (rule Diff_sing_eqpoll[OF x(2) t])
        obtain d where d: "d\<in>D" "d\<inter>T=0" using p by blast
        have y: "\<exists>u\<in>?D(x). u\<inter>(T-{x})=0" by (rule bexI[where x=d], use d x(2) in auto)
        have "\<exists>u\<in>F. u\<inter>(T-{x})=0"
          by (rule mp[OF mp[OF spec[OF f(3)[unfolded answers_size_def]] e] y])
        then obtain u where u: "u\<in>F" "u\<inter>(T-{x})=0" by blast
        have m: "x\<notin>u" using subsetD[OF FinD[OF f(2)] u(1)] by blast
        have h: "u\<inter>T=0" using m u(2) by auto
        have b: "u\<in>cons(a,\<Union>L)" using f(1) u(1) by blast
        show ?thesis by (rule bexI[OF _ b], rule h)
      qed
    qed
  qed
qed

lemma list_finite_part:
  assumes f: "F\<in>Fin(D)" and a: "a\<in>D"
  shows "\<exists>g\<in>nat->D. \<forall>x\<in>F. \<exists>j\<in>nat. g`j=x"
proof -
  obtain n where n: "n\<in>nat" and e: "F\<approx>n" using Fin_into_Finite[OF f] unfolding Finite_def by blast
  obtain h where h: "h\<in>bij(n,F)" using eqpoll_sym[OF e] unfolding eqpoll_def by blast
  let ?g = "\<lambda>i\<in>nat. if i\<in>n then h`i else a"
  have t: "?g\<in>nat->D"
  proof (rule lam_type)
    fix i assume "i\<in>nat"
    show "(if i\<in>n then h`i else a)\<in>D"
    proof (cases "i\<in>n")
      case True
      have u: "h`i\<in>D" by (rule subsetD[OF FinD[OF f] apply_type[OF bij_is_fun[OF h] True]])
      show ?thesis by (simp add: u True)
    next
      case False show ?thesis by (simp add: a False)
    qed
  qed
  show ?thesis
  proof (rule bexI[OF _ t], rule ballI)
    fix x assume x: "x\<in>F"
    obtain i where i: "i\<in>n" "h`i=x" using x bij_is_surj[OF h] unfolding surj_def by blast
    have y: "i\<in>nat" by (rule Ord_trans[OF i(1) n Ord_nat])
    show "\<exists>j\<in>nat. ?g`j=x" by (rule bexI[OF _ y], simp add: y i)
  qed
qed

theorem countable_replies:
  assumes c: "indexed_choice(nat)" and a: "a\<in>D" and d: "\<forall>u\<in>D. Finite(u)"
    and f: "\<And>t. t\<in>T \<Longrightarrow> Finite(B(t))"
    and h: "hits_all(T,D,\<lambda>t u. u\<inter>B(t)=0)"
  shows "short_list(nat,T,D,\<lambda>t u. u\<inter>B(t)=0)"
proof (rule collect_indexed[where A="\<lambda>n t. B(t)\<approx>n", OF InfCard_nat c])
  fix t assume t: "t\<in>T"
  show "\<exists>i\<in>nat. B(t)\<approx>i" using f[OF t] unfolding Finite_def .
next
  fix i assume i: "i\<in>nat"
  obtain F where u: "F\<in>Fin(D)" "answers_size(i,D,F)" using finite_replies[OF i d] by blast
  obtain g where g: "g\<in>nat->D" "\<forall>x\<in>F. \<exists>j\<in>nat. g`j=x" using list_finite_part[OF u(1) a] by blast
  show "short_list(nat,{t\<in>T. B(t)\<approx>i},D,\<lambda>t v. v\<inter>B(t)=0)"
  proof (unfold short_list_def, rule bexI[OF _ g(1)], rule ballI)
    fix t assume "t\<in>{t\<in>T. B(t)\<approx>i}"
    then have t: "t\<in>T" and e: "B(t)\<approx>i" by auto
    have y: "\<exists>x\<in>F. x\<inter>B(t)=0" by (rule mp[OF mp[OF spec[OF u(2)[unfolded answers_size_def]] e]
        bspec[OF h[unfolded hits_all_def] t]])
    obtain x where x: "x\<in>F" "x\<inter>B(t)=0" using y by blast
    obtain j where j: "j\<in>nat" "g`j=x" using bspec[OF g(2) x(1)] by blast
    show "\<exists>j\<in>nat. g`j\<inter>B(t)=0" by (rule bexI[OF _ j(1)], simp add: j(2) x(2))
  qed
qed

end
