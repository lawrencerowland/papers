theory Dense_Classes
  imports Continuous_Tables
begin

section \<open>A test input with dense classes and a positive distance between classes\<close>

definition agree_late :: "vertex \<Rightarrow> vertex \<Rightarrow> bool" where
  "agree_late x y \<longleftrightarrow> (\<exists>n. \<forall>i\<ge>n. x i = y i)"

definition third :: "vertex \<Rightarrow> vertex \<Rightarrow> real" where
  "third x y = (if agree_late x y then 0 else 1/3)"

lemma third_unit: "unit_pseudometric third"
proof -
  have sym: "\<And>x y. agree_late x y=agree_late y x" by (auto simp: agree_late_def eq_commute)
  have tri: "agree_late x z" if xy: "agree_late x y" "agree_late y z" for x y z
  proof -
    obtain n m where "\<forall>i\<ge>n. x i=y i" "\<forall>i\<ge>m. y i=z i" using xy unfolding agree_late_def by blast
    then show ?thesis unfolding agree_late_def by (rule_tac x="max n m" in exI) auto
  qed
  have t: "third x z \<le> third x y+third y z" for x y z
    unfolding third_def by (auto split: if_splits intro: tri)
  have r: "third x x=0" for x by (simp add: third_def agree_late_def)
  have s: "third x y=third y x" for x y by (simp only: third_def sym[of x y])
  have b: "0\<le>third x y \<and> third x y\<le>1" for x y by (simp add: third_def)
  show ?thesis unfolding unit_pseudometric_def using b r s t by blast
qed

definition late_witness :: "comparison set" where
  "late_witness = {p. \<forall>j\<ge>snd (snd p) 0. fst p j=fst (snd p) j}"

lemma late_closed: "closed late_witness"
proof -
  let ?v = "\<lambda>j (p::comparison). (snd (snd p) 0, fst p j, fst (snd p) j)"
  let ?D = "\<lambda>j. {z::nat \<times> bool \<times> bool. fst z \<le> j \<longrightarrow> fst (snd z) = snd (snd z)}"
  have v: "continuous_on UNIV (?v j)" for j
    by (intro continuous_on_Pair,
        rule continuous_on_product_then_coordinatewise[where i=0 and f="\<lambda>p. snd (snd p)"], intro continuous_intros,
        rule continuous_on_product_then_coordinatewise[where i=j and f=fst], intro continuous_intros,
        rule continuous_on_product_then_coordinatewise[where i=j and f="\<lambda>p. fst (snd p)"], intro continuous_intros)
  have o: "open S" for S::"(nat \<times> bool \<times> bool) set"
  proof (subst open_subopen, intro ballI)
    fix p assume p: "p \<in> S"
    have h: "open {p}" proof -
      have eq: "{p} = {fst p} \<times> ({fst (snd p)} \<times> {snd (snd p)})" by auto
      show ?thesis unfolding eq by (intro open_Times open_discrete)
    qed
    show "\<exists>T. open T \<and> p\<in>T \<and> T \<subseteq> S" by (rule exI[of _ "{p}"]) (simp add: p h)
  qed
  have c: "closed (?D j)" for j by (simp add: closed_open o)
  have eq: "late_witness = (\<Inter>j. ?v j -` ?D j)" by (auto simp: late_witness_def)
  show ?thesis unfolding eq by (rule closed_INT, intro ballI, rule closed_vimage[OF c v])
qed

lemma third_analytic: "analytic_input third"
proof (unfold analytic_input_def, intro allI impI)
  fix t :: real assume p: "0<t"
  show "\<exists>C::comparison set. closed C \<and> (\<forall>x y. (third x y<t) = (\<exists>b. (x,y,b)\<in>C))"
  proof (cases "1/3<t")
    case True
    show ?thesis by (rule exI[of _ UNIV]) (use True p in \<open>simp add: third_def\<close>)
  next
    case False
    have eq: "(\<exists>b. (x,y,b)\<in>late_witness) = agree_late x y" for x y
    proof
      assume "\<exists>b. (x,y,b)\<in>late_witness"
      then show "agree_late x y" unfolding agree_late_def by (auto simp: late_witness_def)
    next
      assume "agree_late x y"
      then obtain n where n: "\<forall>i\<ge>n. x i=y i" unfolding agree_late_def by blast
      show "\<exists>b. (x,y,b)\<in>late_witness" by (rule exI[of _ "\<lambda>_. n"]) (simp add: late_witness_def n)
    qed
    show ?thesis by (rule exI[of _ late_witness], rule conjI[OF late_closed]) (use False p in \<open>auto simp: eq third_def\<close>)
  qed
qed

abbreviation black :: vertex where "black \<equiv> \<lambda>_. False"
abbreviation flash :: vertex where "flash \<equiv> \<lambda>i. i=0"
abbreviation white :: vertex where "white \<equiv> \<lambda>_. True"

lemma third_diff: "black\<noteq>flash" "black\<noteq>white"
  by (auto simp: fun_eq_iff)

lemma third_near: "third black flash=0"
proof -
  have "agree_late black flash" unfolding agree_late_def by (rule exI[of _ 1]) auto
  then show ?thesis by (simp add: third_def)
qed

lemma third_far: "third black white=1/3" by (auto simp: third_def agree_late_def)

theorem three_prices:
  obtains A where "gh (model A 2 black) (model A 2 black) = 0"
    "gh (model A 2 black) (model A 2 white) = 1/2"
    "gh (model A 5 black) (model A 5 white) = 1/3"
    "gh (model A 5 black) (model A 5 flash) = 1/5"
proof -
  obtain A where t: "sublevel_trees third A" using simultaneous_trees[OF third_analytic] by blast
  show thesis by (rule that[of A])
    (simp_all add: exact_floor[OF third_unit t] third_diff third_near third_far max_def)
qed
end
