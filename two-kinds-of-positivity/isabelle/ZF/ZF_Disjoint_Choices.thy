theory ZF_Disjoint_Choices
  imports ZF_Label_Order
begin

section \<open>A single numbering of the pieces decides a whole sequence\<close>

definition first_code :: "[i\<Rightarrow>i,i]\<Rightarrow>i" where
  "first_code(c,A) \<equiv> \<mu> n. n\<in>nat \<and> (\<exists>x\<in>A. c(x)=n)"

definition least_decision :: "[i\<Rightarrow>i,i]\<Rightarrow>i" where
  "least_decision(c,A) \<equiv> \<Union>{x\<in>A. c(x)=first_code(c,A)}"

lemma least_decision_in:
  assumes non: "A\<noteq>0" and values: "\<And>x. x\<in>A \<Longrightarrow> c(x)\<in>nat"
    and un: "\<And>x y. x\<in>A \<Longrightarrow> y\<in>A \<Longrightarrow> c(x)=c(y) \<Longrightarrow> x=y"
  shows "least_decision(c,A)\<in>A"
proof -
  obtain a where a: "a\<in>A" using non by blast
  let ?P = "\<lambda>n. n\<in>nat \<and> (\<exists>x\<in>A. c(x)=n)"
  have start: "?P(c(a))" using a values[OF a] by blast
  have "?P(first_code(c,A))" unfolding first_code_def
    by (rule LeastI[where P="?P", OF start nat_into_Ord[OF values[OF a]]])
  then obtain x where x: "x\<in>A" "c(x)=first_code(c,A)" by blast
  have "{y\<in>A. c(y)=first_code(c,A)}={x}"
    by (rule equalityI) (use x in \<open>auto intro: un\<close>)
  then show ?thesis using x(1) unfolding least_decision_def by simp
qed

theorem disjoint_choices:
  assumes cc: "countable_chain_condition(Q,r)"
    and live: "\<And>i. i\<in>nat \<Longrightarrow> H(i)\<noteq>0"
    and val: "\<And>i. i\<in>nat \<Longrightarrow> H(i)\<subseteq>X(i)"
    and pos: "\<And>i x. i\<in>nat \<Longrightarrow> x\<in>H(i) \<Longrightarrow> P(i,x)\<in>Q"
    and refl: "\<And>p. p\<in>Q \<Longrightarrow> \<langle>p,p\<rangle>\<in>r"
    and sep: "\<And>i j x y. i\<in>nat \<Longrightarrow> j\<in>nat \<Longrightarrow> x\<in>H(i) \<Longrightarrow> y\<in>H(j) \<Longrightarrow>
                   \<not>opposite(Q,r,P(i,x),P(j,y)) \<Longrightarrow> i=j \<and> x=y"
  shows "\<exists>f. f\<in>Pi(nat,X)"
proof -
  let ?A = "\<Union>i\<in>nat. {P(i,x). x\<in>H(i)}"
  have sub: "?A\<subseteq>Q" by (intro subsetI, elim UN_E RepFunE) (auto intro: pos)
  have anti: "\<forall>p\<in>?A. \<forall>q\<in>?A. p\<noteq>q \<longrightarrow> opposite(Q,r,p,q)"
  proof (intro ballI impI)
    fix p q assume p: "p\<in>?A" and q: "q\<in>?A" and diff: "p\<noteq>q"
    obtain i x where i: "i\<in>nat" "x\<in>H(i)" "p=P(i,x)" using p by blast
    obtain j y where j: "j\<in>nat" "y\<in>H(j)" "q=P(j,y)" using q by blast
    show "opposite(Q,r,p,q)"
    proof (rule ccontr)
      assume "\<not>opposite(Q,r,p,q)"
      then have "i=j \<and> x=y" by (rule_tac sep[OF i(1) j(1) i(2) j(2)]) (simp add: i j)
      then show False using i j diff by auto
    qed
  qed
  have "?A \<lesssim> nat" using cc sub anti unfolding countable_chain_condition_def by blast
  then obtain e where e: "e\<in>inj(?A,nat)" unfolding lepoll_def by blast
  let ?c = "\<lambda>i x. e`P(i,x)"
  have inA: "\<And>i x. i\<in>nat \<Longrightarrow> x\<in>H(i) \<Longrightarrow> P(i,x)\<in>?A" by blast
  show ?thesis
  proof (rule exI[where x="\<lambda>i\<in>nat. least_decision(?c(i),H(i))"], rule lam_type)
    fix i assume i: "i\<in>nat"
    show "least_decision(?c(i),H(i))\<in>X(i)"
    proof (rule subsetD[OF val[OF i]], rule least_decision_in[OF live[OF i]])
      fix x assume x: "x\<in>H(i)"
      show "?c(i,x)\<in>nat" by (rule apply_type[OF inj_is_fun[OF e] inA[OF i x]])
    next
      fix x y assume x: "x\<in>H(i)" and y: "y\<in>H(i)" and eq: "?c(i,x)=?c(i,y)"
      have same: "P(i,x)=P(i,y)" by (rule inj_apply_equality[OF e eq inA[OF i x] inA[OF i y]])
      have z: "P(i,x)\<in>Q" by (rule pos[OF i x])
      have "\<not>opposite(Q,r,P(i,x),P(i,y))"
        unfolding opposite_def by (intro notI, elim notE, rule bexI[OF _ z], rule conjI)
          (rule refl[OF z], subst same[symmetric], rule refl[OF z])
      then show "x=y" by (rule conjunct2[OF sep[OF i i x y]])
    qed
  qed
qed

end
