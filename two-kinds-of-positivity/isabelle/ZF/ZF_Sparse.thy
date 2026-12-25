theory ZF_Sparse
  imports ZF_Label_Order
begin

lemma finite_image_lepoll:
  assumes fin: "Finite(A)"
  shows "{f(x). x\<in>A} \<lesssim> A"
  using fin
proof (induct rule: Finite_induct)
  case 0 then show ?case by (simp add: lepoll_refl)
next
  case (cons a B)
  have "{f(x). x\<in>cons(a,B)} = cons(f(a),{f(x). x\<in>B})" by auto
  then show ?case by (simp only: cons_lepoll_cong[OF cons.hyps(3) cons.hyps(2)])
qed

lemma finite_countable:
  assumes fin: "Finite(A)"
  shows "A \<lesssim> nat"
proof -
  obtain n where n: "n\<in>nat" "A\<approx>n" using fin unfolding Finite_def by (rule bexE)
  have "n\<subseteq>nat" by (rule OrdmemD[OF n(1) Ord_nat])
  show ?thesis by (rule lepoll_trans[OF eqpoll_imp_lepoll[OF n(2)] subset_imp_lepoll[OF \<open>n\<subseteq>nat\<close>]])
qed

context label_order
begin

definition layer :: "[i,i] \<Rightarrow> i" where
  "layer(A,n) \<equiv> {p\<in>A. ht(p)=n}"

lemma narrow:
  assumes sub: "A\<subseteq>nodes" and ant: "\<forall>p\<in>A. \<forall>q\<in>A. p\<noteq>q \<longrightarrow> opposite(nodes,steps,p,q)"
    and n: "n\<in>nat"
  shows "layer(A,n) \<lesssim> Pi(n,B)"
proof -
  have tp: "\<And>p. p\<in>layer(A,n) \<Longrightarrow> branch(p)\<in>Pi(n,B)"
  proof -
    fix p assume p: "p\<in>layer(A,n)"
    have nd: "p\<in>nodes" and h: "ht(p)=n" using p sub unfolding layer_def by blast+
    show "branch(p)\<in>Pi(n,B)" using node_desc(2)[OF nd] h by simp
  qed
  have unique: "\<And>p q. p\<in>layer(A,n) \<Longrightarrow> q\<in>layer(A,n) \<Longrightarrow> branch(p)=branch(q) \<Longrightarrow> p=q"
  proof -
    fix p q assume a: "p\<in>layer(A,n)" "q\<in>layer(A,n)" "branch(p)=branch(q)"
    have d: "p\<in>nodes" "q\<in>nodes" "ht(p)=n" "ht(q)=n" using a sub unfolding layer_def by blast+
    have h: "ht(p)\<in>succ(n)" using d(3) by simp
    obtain s where s: "s\<in>nodes" "\<langle>s,p\<rangle>\<in>steps"
      "\<forall>t\<in>nodes. branch(t)=branch(p) \<longrightarrow> ht(t)=ht(p) \<longrightarrow> \<langle>s,t\<rangle>\<in>steps"
      using farther[OF d(1) h nat_succI[OF n]] by blast
    have sq: "\<langle>s,q\<rangle>\<in>steps" using bspec[OF s(3) d(2)] a(3) d(3,4) by simp
    have "\<not>opposite(nodes,steps,p,q)" using s(1,2) sq unfolding opposite_def by blast
    with a(1,2) ant show "p=q" unfolding layer_def by blast
  qed
  show ?thesis unfolding lepoll_def
    by (rule exI[where x="\<lambda>p\<in>layer(A,n). branch(p)"], unfold inj_def, auto intro: lam_type tp unique)
qed
lemma arbitrarily_high:
  assumes sub: "A\<subseteq>nodes" and big: "\<not>A \<lesssim> nat"
    and fin: "\<And>n. n\<in>nat \<Longrightarrow> Finite(layer(A,n))" and i: "i\<in>nat"
  shows "\<exists>n\<in>nat. i\<in>n \<and> layer(A,n)\<noteq>0"
proof (rule ccontr)
  assume no: "\<not>(\<exists>n\<in>nat. i\<in>n \<and> layer(A,n)\<noteq>0)"
  have "A \<subseteq> (\<Union>m\<in>succ(i). layer(A,m))"
  proof (rule subsetI)
    fix p assume p: "p\<in>A"
    have h: "ht(p)\<in>nat" by (rule node_desc(1)[OF subsetD[OF sub p]])
    have l: "p\<in>layer(A,ht(p))" using p unfolding layer_def by simp
    have "i\<notin>ht(p)" using h no l by blast
    then have "ht(p)\<in>succ(i)" using Ord_linear[OF nat_into_Ord[OF h] nat_into_Ord[OF i]] by auto
    then show "p\<in>(\<Union>m\<in>succ(i). layer(A,m))" using l by blast
  qed
  moreover have "Finite(\<Union>m\<in>succ(i). layer(A,m))"
  proof (rule finite_indexed_union[OF nat_into_Finite[OF nat_succI[OF i]]])
    fix m assume m: "m\<in>succ(i)"
    have "m\<in>nat" by (rule Ord_trans[OF m nat_succI[OF i] Ord_nat])
    then show "Finite(layer(A,m))" by (rule fin)
  qed
  ultimately have "Finite(A)" by (rule subset_Finite)
  then show False by (rule notE[OF big finite_countable])
qed

theorem sparse_labels:
  assumes ma: ma_countable
  shows "\<exists>S. (\<forall>n\<in>nat. S`n \<subseteq> L(n) \<and> S`n \<lesssim> Pi(n,B) \<and> Finite(S`n)) \<and>
             (\<forall>i\<in>nat. \<exists>n\<in>nat. i\<in>n \<and> S`n\<noteq>0)"
proof -
  obtain A where sub: "A\<subseteq>nodes" and ant: "\<forall>p\<in>A. \<forall>q\<in>A. p\<noteq>q \<longrightarrow> opposite(nodes,steps,p,q)"
    and big: "\<not>A \<lesssim> nat" using wide[OF ma] by (elim exE conjE)
  have small: "\<And>n. n\<in>nat \<Longrightarrow> layer(A,n) \<lesssim> Pi(n,B)" by (rule narrow[OF sub ant])
  have fin: "\<And>n. n\<in>nat \<Longrightarrow> Finite(layer(A,n))"
    by (rule lepoll_Finite[OF small finite_levels[OF finite]]) assumption+
  let ?R = "\<lambda>n. {label(p). p\<in>layer(A,n)}"
  let ?S = "\<lambda>n\<in>nat. ?R(n)"
  show ?thesis
  proof (rule exI[where x="?S"], intro conjI ballI)
    fix n assume n: "n\<in>nat"
    have "?R(n)\<subseteq>L(n)"
    proof (rule subsetI, elim RepFunE)
      fix x p assume p: "p\<in>layer(A,n)" and x: "x=label(p)"
      have nd: "p\<in>nodes" and h: "ht(p)=n" using p sub unfolding layer_def by blast+
      show "x\<in>L(n)" using node_desc(3)[OF nd] h x by simp
    qed
    then show "?S`n\<subseteq>L(n)" using n by simp
  next
    fix n assume n: "n\<in>nat"
    have "?R(n) \<lesssim> Pi(n,B)" by (rule lepoll_trans[OF finite_image_lepoll[OF fin[OF n]] small[OF n]])
    then show "?S`n \<lesssim> Pi(n,B)" using n by simp
  next
    fix n assume n: "n\<in>nat"
    show "Finite(?S`n)" by (simp add: n Finite_RepFun[OF fin[OF n]])
  next
    fix i assume i: "i\<in>nat"
    obtain n where n: "n\<in>nat" "i\<in>n" "layer(A,n)\<noteq>0"
      using arbitrarily_high[OF sub big fin i] by blast
    have "?R(n)\<noteq>0" using n(3) by blast
    then show "\<exists>n\<in>nat. i\<in>n \<and> ?S`n\<noteq>0" by (rule_tac x=n in bexI) (use n in auto)
  qed
qed

end
end
