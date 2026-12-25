theory Build_Column
  imports Long_Chains
begin

section \<open>Existence from a list of the countable specifications\<close>

definition consistent_bits :: "('v set \<times> bool) \<Rightarrow> ('v set \<times> bool) \<Rightarrow> bool" where
  "consistent_bits p q \<longleftrightarrow> finite (fst p) \<and> (fst p = fst q \<longrightarrow> snd p = snd q)"

lemma add_star:
  fixes S :: "('v set \<times> bool) set"
  assumes old: "together consistent_bits S" and unused: "x \<notin> (\<Union>p\<in>S. fst p)"
  shows "together consistent_bits (S \<union> ((\<lambda>y. ({x,y},P y)) ` A))"
proof -
  have sep: "\<And>y p. p\<in>S \<Longrightarrow> fst p \<noteq> {x,y}" using unused by blast
  have uniq: "\<And>u v. {x,u} = {x,v} \<Longrightarrow> u=v" by (auto simp: set_eq_iff) metis
  let ?T = "(\<lambda>y. ({x,y},P y)) ` A"
  have a: "\<And>p. p\<in>S \<Longrightarrow> finite (fst p)" using old unfolding together_def consistent_bits_def by blast
  have fresh: "\<And>p q. p\<in>S \<Longrightarrow> q\<in>?T \<Longrightarrow> fst p \<noteq> fst q"
    by (elim imageE) (simp add: sep)
  have finite': "\<And>p. p\<in>?T \<Longrightarrow> finite (fst p)" by auto
  have b: "\<And>p q. p\<in>S \<Longrightarrow> q\<in>?T \<Longrightarrow> consistent_bits p q"
    unfolding consistent_bits_def using a fresh by blast
  have c: "\<And>p q. p\<in>?T \<Longrightarrow> q\<in>S \<Longrightarrow> consistent_bits p q"
    unfolding consistent_bits_def using finite' fresh by blast
  have d: "\<And>p q. p\<in>?T \<Longrightarrow> q\<in>?T \<Longrightarrow> consistent_bits p q"
    by (elim imageE) (simp add: consistent_bits_def, metis uniq)
  show ?thesis using old b c d unfolding together_def by blast
qed

theorem construct_column:
  fixes l :: "'v \<Rightarrow> nat" and j :: "'i::wellorder \<Rightarrow> nat"
    and A C :: "'i \<Rightarrow> 'v set" and P :: "'i \<Rightarrow> 'v \<Rightarrow> bool"
  assumes levels: "\<And>x. l x \<le> h"
    and large: "\<And>d T. 0 < d \<Longrightarrow> d \<le> h \<Longrightarrow> countable T \<Longrightarrow> \<exists>x. x \<notin> T \<and> l x = d"
    and small: "\<And>i::'i. countable {..<i}"
    and good: "\<And>i. 0 < j i" "\<And>i. j i \<le> h" "\<And>i. countable (A i)" "\<And>i. countable (C i)"
    and lists: "\<And>d D B Q. 0 < d \<Longrightarrow> d \<le> h \<Longrightarrow> countable D \<Longrightarrow> countable B \<Longrightarrow>
          \<exists>i. j i = d \<and> A i = D \<and> C i = B \<and> (\<forall>y\<in>D. P i y = Q y)"
  shows "\<exists>r. column l r h"
proof -
  let ?W = "\<lambda>i S. \<exists>x. x \<notin> C i \<and> l x = j i \<and> (\<forall>y\<in>A i. ({x,y},P i y)\<in>S)"
  have step: "\<And>i S. countable S \<Longrightarrow> together consistent_bits S \<Longrightarrow>
    \<exists>U. countable U \<and> together consistent_bits U \<and> S \<subseteq> U \<and> ?W i U"
  proof -
    fix i and S :: "('v set \<times> bool) set" assume s: "countable S" "together consistent_bits S"
    have keys: "\<And>p. p\<in>S \<Longrightarrow> finite (fst p)" using s(2) unfolding together_def consistent_bits_def by blast
    have ct: "countable (C i \<union> (\<Union>p\<in>S. fst p))"
      by (intro countable_Un good countable_UN s(1) countable_finite keys)
    obtain x where x: "x \<notin> C i \<union> (\<Union>p\<in>S. fst p)" "l x = j i"
      using large[OF good(1,2) ct] by blast
    let ?U = "S \<union> ((\<lambda>y. ({x,y},P i y)) ` A i)"
    have con: "together consistent_bits ?U" by (rule add_star[OF s(2)]) (use x in auto)
    have ct': "countable ?U" using s(1) good(3) by auto
    have wish: "?W i ?U" using x by (intro exI[of _ x]) auto
    show "\<exists>U. countable U \<and> together consistent_bits U \<and> S \<subseteq> U \<and> ?W i U"
      by (intro exI[of _ ?U]) (intro conjI ct' con Un_upper1 wish)
  qed
  have "\<exists>D. together consistent_bits D \<and> {} \<subseteq> D \<and> (\<forall>i. ?W i D)"
    by (rule long_chain[OF small, where W="?W"]) (simp, simp add: together_def, rule step, assumption+, blast)
  then obtain D where D: "together consistent_bits D" "\<forall>i. ?W i D" by blast
  let ?r = "\<lambda>x y. near (l x) (l y) \<and> ({x,y},True)\<in>D"
  have "column l ?r h"
  proof
    show "\<And>v. l v \<le> h" by (rule levels)
    show "\<And>x y. ?r x y = ?r y x" by (auto simp: near_def insert_commute)
    show "\<And>x y. ?r x y \<Longrightarrow> near (l x) (l y)" by simp
    fix d and B E :: "'v set" and Q :: "'v \<Rightarrow> bool"
    assume size: "0 < d" "d \<le> h" "countable B" "countable E"
      and adj: "\<And>x. x\<in>B \<Longrightarrow> Q x \<Longrightarrow> near d (l x)"
    obtain i where i: "j i = d" "A i = B" "C i = E" "\<forall>y\<in>B. P i y = Q y"
      using lists[OF size, of Q] by blast
    obtain x where x: "x \<notin> C i" "l x = j i" "\<forall>y\<in>A i. ({x,y},P i y)\<in>D" using D(2) by blast
    have read: "\<And>y. y\<in>B \<Longrightarrow> (({x,y},True)\<in>D) = Q y"
    proof -
      fix y assume y: "y\<in>B"
      have bit: "({x,y},Q y)\<in>D" using x(3) y i by auto
      have "({x,y},True)\<in>D \<Longrightarrow> consistent_bits ({x,y},True) ({x,y},Q y)"
        using bit D(1) unfolding together_def by blast
      then show "(({x,y},True)\<in>D) = Q y" using bit by (cases "Q y") (auto simp: consistent_bits_def)
    qed
    show "\<exists>x. x\<notin>E \<and> l x = d \<and> (\<forall>y\<in>B. ?r x y = Q y)"
      by (intro exI[of _ x]) (use x i read adj in auto)
  qed
  then show ?thesis by blast
qed

end
