theory ZF_Label_Order
  imports ZF_Branches ZF_Width
begin

section \<open>The countable instance of Martin's axiom used here\<close>

definition opposite :: "[i,i,i,i] \<Rightarrow> o" where
  "opposite(P,r,p,q) \<equiv> \<not>(\<exists>s\<in>P. \<langle>s,p\<rangle>\<in>r \<and> \<langle>s,q\<rangle>\<in>r)"

definition countable_chain_condition :: "[i,i] \<Rightarrow> o" where
  "countable_chain_condition(P,r) \<equiv>
   \<forall>A. A\<subseteq>P \<longrightarrow> (\<forall>p\<in>A. \<forall>q\<in>A. p\<noteq>q \<longrightarrow> opposite(P,r,p,q)) \<longrightarrow> A \<lesssim> nat"

definition dense_requests :: "[i,i,i] \<Rightarrow> o" where
  "dense_requests(P,r,D) \<equiv> D\<in>nat -> Pow(P) \<and> (\<forall>i\<in>nat. \<forall>p\<in>P. \<exists>q\<in>D`i. \<langle>q,p\<rangle>\<in>r)"

definition meets_directed :: "[i,i,i] \<Rightarrow> o" where
  "meets_directed(F,r,D) \<equiv>
    (\<forall>p\<in>F. \<forall>q\<in>F. \<exists>s\<in>F. \<langle>s,p\<rangle>\<in>r \<and> \<langle>s,q\<rangle>\<in>r) \<and> (\<forall>i\<in>nat. \<exists>p\<in>F. p\<in>D`i)"

definition ma_countable :: "o" where
  "ma_countable \<equiv> \<forall>P r D. P\<noteq>0 \<longrightarrow> r\<subseteq>P\<times>P \<longrightarrow> partial_order_on(P,r) \<longrightarrow>
    countable_chain_condition(P,r) \<longrightarrow> dense_requests(P,r,D) \<longrightarrow>
    (\<exists>F. F\<subseteq>P \<and> meets_directed(F,r,D))"

section \<open>Extra labels are forgotten on strict extension\<close>

definition ht :: "i \<Rightarrow> i" where "ht(p) \<equiv> fst(p)"
definition branch :: "i \<Rightarrow> i" where "branch(p) \<equiv> fst(snd(p))"
definition label :: "i \<Rightarrow> i" where "label(p) \<equiv> snd(snd(p))"

definition advances :: "[i,i] \<Rightarrow> o" where
  "advances(q,p) \<equiv> q=p \<or> (ht(p)\<in>ht(q) \<and> branch(p) \<subseteq> branch(q))"

locale label_order =
  fixes B L :: "i \<Rightarrow> i"
  assumes nonempty: "\<And>n. n\<in>nat \<Longrightarrow> B(n)\<noteq>0"
    and finite: "\<And>n. n\<in>nat \<Longrightarrow> Finite(B(n))"
    and labels: "\<And>n. n\<in>nat \<Longrightarrow> L(n)\<noteq>0"
    and missing: "\<not>(\<exists>f. f\<in>Pi(nat,B))"
begin

definition nodes :: i where
  "nodes \<equiv> \<Union>n\<in>nat. {n} \<times> (Pi(n,B) \<times> L(n))"
definition steps :: i where
  "steps \<equiv> {t\<in>nodes\<times>nodes. advances(fst(t),snd(t))}"
definition requests :: i where
  "requests \<equiv> \<lambda>i\<in>nat. {p\<in>nodes. i\<in>ht(p)}"

lemma node:
  assumes "n\<in>nat" "t\<in>Pi(n,B)" "x\<in>L(n)"
  shows "\<langle>n,t,x\<rangle>\<in>nodes"
  unfolding nodes_def by (rule UN_I[OF assms(1)]) (use assms in auto)

lemma node_desc:
  assumes "p\<in>nodes"
  shows "ht(p)\<in>nat" "branch(p)\<in>Pi(ht(p),B)" "label(p)\<in>L(ht(p))" "p=\<langle>ht(p),branch(p),label(p)\<rangle>"
  using assms unfolding nodes_def ht_def branch_def label_def by auto

lemma step_iff [simp]: "\<langle>q,p\<rangle>\<in>steps \<longleftrightarrow> q\<in>nodes \<and> p\<in>nodes \<and> advances(q,p)"
  by (simp add: steps_def)

lemma grows: "\<langle>q,p\<rangle>\<in>steps \<Longrightarrow> branch(p) \<subseteq> branch(q)"
  by (auto simp: advances_def)

lemma step_refl: "p\<in>nodes \<Longrightarrow> \<langle>p,p\<rangle>\<in>steps"
  by (simp add: advances_def)

lemma step_trans:
  assumes a: "\<langle>p,q\<rangle>\<in>steps" and b: "\<langle>q,s\<rangle>\<in>steps"
  shows "\<langle>p,s\<rangle>\<in>steps"
proof -
  have p: "p\<in>nodes" using a by simp
  have ord: "Ord(ht(p))" by (rule nat_into_Ord[OF node_desc(1)[OF p]])
  have adv: "advances(p,s)" using a b ord unfolding step_iff advances_def
    by (blast intro: Ord_trans subset_trans)
  then show ?thesis using p b by auto
qed

lemma step_antisym: "\<langle>p,q\<rangle>\<in>steps \<Longrightarrow> \<langle>q,p\<rangle>\<in>steps \<Longrightarrow> p=q"
  unfolding step_iff advances_def by (blast dest: mem_asym)

lemma ordered: "partial_order_on(nodes,steps)"
  unfolding partial_order_on_def preorder_on_def refl_def trans_on_def antisym_def
  by (intro conjI ballI allI impI) (auto intro: step_refl step_trans step_antisym simp del: step_iff)

lemma nonempty_order: "nodes\<noteq>0"
proof -
  obtain x where x: "x\<in>L(0)" using labels[OF nat_0I] by blast
  have "\<langle>0,0,x\<rangle>\<in>nodes" by (rule node[OF nat_0I _ x]) simp
  then show ?thesis by blast
qed

lemma farther:
  assumes p: "p\<in>nodes" and h: "ht(p)\<in>n" and n: "n\<in>nat"
  shows "\<exists>q\<in>nodes. ht(q)=n \<and> \<langle>q,p\<rangle>\<in>steps \<and>
           (\<forall>s\<in>nodes. branch(s)=branch(p) \<longrightarrow> ht(s)=ht(p) \<longrightarrow> \<langle>q,s\<rangle>\<in>steps)"
proof -
  have sub: "ht(p)\<subseteq>n" by (rule OrdmemD[OF h nat_into_Ord[OF n]])
  obtain t where t: "t\<in>Pi(n,B)" "branch(p)\<subseteq>t"
    using extend_branch[OF nonempty n node_desc(2)[OF p] sub] by (rule bexE)
  obtain x where x: "x\<in>L(n)" using labels[OF n] by blast
  have q: "\<langle>n,t,x\<rangle>\<in>nodes" by (rule node[OF n t(1) x])
  show ?thesis by (rule bexI[OF _ q]) (use p h t(2) q in \<open>auto simp: advances_def ht_def branch_def\<close>)
qed

lemma requests_dense: "dense_requests(nodes,steps,requests)"
proof (unfold dense_requests_def, intro conjI)
  show "requests\<in>nat -> Pow(nodes)" unfolding requests_def by (rule lam_type) auto
  show "\<forall>i\<in>nat. \<forall>p\<in>nodes. \<exists>q\<in>requests`i. \<langle>q,p\<rangle>\<in>steps"
  proof (intro ballI)
    fix i p assume i: "i\<in>nat" and p: "p\<in>nodes"
    let ?n = "succ(ht(p)\<union>i)"
    have n: "?n\<in>nat" by (rule nat_succI[OF Un_nat_type[OF node_desc(1)[OF p] i]])
    have h: "ht(p)\<in>?n" and j: "i\<in>?n"
      using Ord_linear[OF nat_into_Ord[OF node_desc(1)[OF p]] nat_into_Ord[OF i]] nat_into_Ord[OF i] nat_into_Ord[OF node_desc(1)[OF p]]
      by (auto dest: OrdmemD)
    obtain q where q: "q\<in>nodes" "ht(q)=?n" "\<langle>q,p\<rangle>\<in>steps" using farther[OF p h n] by blast
    have "q\<in>requests`i" by (simp add: i requests_def q j)
    then show "\<exists>q\<in>requests`i. \<langle>q,p\<rangle>\<in>steps" using q(3) by blast
  qed
qed

lemma agree:
  assumes p: "p\<in>nodes" "i\<in>ht(p)" and q: "q\<in>nodes" "i\<in>ht(q)"
      and s: "\<langle>s,p\<rangle>\<in>steps" "\<langle>s,q\<rangle>\<in>steps"
  shows "branch(p)`i=branch(q)`i"
proof -
  have f: "branch(s)\<in>Pi(ht(s),B)" by (rule node_desc(2)) (use s(1) in simp)
  have pa: "\<langle>i,branch(p)`i\<rangle>\<in>branch(s)"
    by (rule subsetD[OF grows[OF s(1)] apply_Pair[OF node_desc(2)[OF p(1)] p(2)]])
  have qa: "\<langle>i,branch(q)`i\<rangle>\<in>branch(s)"
    by (rule subsetD[OF grows[OF s(2)] apply_Pair[OF node_desc(2)[OF q(1)] q(2)]])
  show ?thesis using apply_equality[OF pa f] apply_equality[OF qa f] by simp
qed

lemma no_filter:
  assumes sub: "F\<subseteq>nodes" and meet: "meets_directed(F,steps,requests)"
  shows False
proof -
  let ?I = "\<lambda>i. {q\<in>F. i\<in>ht(q)}"
  have "(\<lambda>i\<in>nat. \<Union>q\<in>?I(i). branch(q)`i)\<in>Pi(nat,B)"
  proof (rule lam_type)
    fix i assume i: "i\<in>nat"
    obtain p where p: "p\<in>F" "p\<in>requests`i" using meet i unfolding meets_directed_def by blast
    have h: "i\<in>ht(p)" using p(2) by (simp add: requests_def i)
    have node: "p\<in>nodes" by (rule subsetD[OF sub p(1)])
    have val: "branch(p)`i \<in> B(i)" by (rule apply_type[OF node_desc(2)[OF node] h])
    have "(\<Union>q\<in>?I(i). branch(q)`i) = branch(p)`i"
    proof (rule equalityI)
      show "(\<Union>q\<in>?I(i). branch(q)`i) \<subseteq> branch(p)`i"
      proof (rule UN_least)
        fix q assume qp: "q\<in>?I(i)"
        have q: "q\<in>F" "i\<in>ht(q)" using qp by auto
        obtain s where s: "\<langle>s,p\<rangle>\<in>steps" "\<langle>s,q\<rangle>\<in>steps"
          using meet p(1) q(1) unfolding meets_directed_def by blast
        have "branch(p)`i=branch(q)`i" by (rule agree[OF node h subsetD[OF sub q(1)] q(2) s])
        then show "branch(q)`i \<subseteq> branch(p)`i" by simp
      qed
      show "branch(p)`i \<subseteq> (\<Union>q\<in>?I(i). branch(q)`i)" by (rule UN_upper) (use p h in auto)
    qed
    then show "(\<Union>q\<in>?I(i). branch(q)`i)\<in>B(i)" using val by simp
  qed
  with missing show False by blast
qed

lemma wide:
  assumes ma: ma_countable
  shows "\<exists>A. A\<subseteq>nodes \<and> (\<forall>p\<in>A. \<forall>q\<in>A. p\<noteq>q \<longrightarrow> opposite(nodes,steps,p,q)) \<and> \<not>A \<lesssim> nat"
proof -
  have "steps\<subseteq>nodes\<times>nodes" unfolding steps_def by auto
  have fail: "\<not>countable_chain_condition(nodes,steps)"
  proof
    assume cc: "countable_chain_condition(nodes,steps)"
    have "\<exists>F. F\<subseteq>nodes \<and> meets_directed(F,steps,requests)"
      by (rule ma[unfolded ma_countable_def, THEN spec, THEN spec, THEN spec, rule_format,
               OF nonempty_order \<open>steps\<subseteq>nodes\<times>nodes\<close> ordered cc requests_dense])
    then show False using no_filter by blast
  qed
  show ?thesis
  proof (rule ccontr)
    assume bad: "\<not>(\<exists>A. A\<subseteq>nodes \<and> (\<forall>p\<in>A. \<forall>q\<in>A. p\<noteq>q \<longrightarrow> opposite(nodes,steps,p,q)) \<and> \<not>A \<lesssim> nat)"
    have "countable_chain_condition(nodes,steps)"
    proof (unfold countable_chain_condition_def, intro allI impI)
      fix A assume sub: "A\<subseteq>nodes" and ant: "\<forall>p\<in>A. \<forall>q\<in>A. p\<noteq>q \<longrightarrow> opposite(nodes,steps,p,q)"
      show "A \<lesssim> nat"
      proof (rule ccontr)
        assume no: "\<not> A \<lesssim> nat"
        show False by (rule notE[OF bad], rule exI[where x=A], rule conjI[OF sub conjI[OF ant no]])
      qed
    qed
    then show False by (rule notE[OF fail])
  qed
qed

end
end
