section \<open>Choice at a fixed index set\<close>
theory Indexed_Choice imports ZF
begin

text \<open>K is the index set used for lists. Lists may repeat entries. The
  axiom is always a premise. A choice inside Y applies to any relation
  whose rows are nonempty subsets of Y.\<close>

definition choose_in :: "[i,i]\<Rightarrow>o" where
  "choose_in(K,Y) \<equiv> \<forall>r. (\<forall>i\<in>K. \<exists>y\<in>Y. \<langle>i,y\<rangle>\<in>r) \<longrightarrow>
    (\<exists>f\<in>K->Y. \<forall>i\<in>K. \<langle>i,f`i\<rangle>\<in>r)"

definition indexed_choice :: "i\<Rightarrow>o" where
  "indexed_choice(K) \<equiv> \<forall>Y. choose_in(K,Y)"

lemma choose_rows:
  assumes c: "choose_in(K,Y)" and a: "\<And>i. i\<in>K \<Longrightarrow> \<exists>y\<in>Y. R(i,y)"
  shows "\<exists>f\<in>K->Y. \<forall>i\<in>K. R(i,f`i)"
proof -
  let ?r = "{p\<in>K\<times>Y. R(fst(p),snd(p))}"
  have t: "\<forall>i\<in>K. \<exists>y\<in>Y. \<langle>i,y\<rangle>\<in>?r"
  proof (rule ballI)
    fix i assume i: "i\<in>K"
    obtain y where y: "y\<in>Y" and s: "R(i,y)" using a[OF i] by blast
    show "\<exists>y\<in>Y. \<langle>i,y\<rangle>\<in>?r" by (rule bexI[OF _ y], simp add: i y s)
  qed
  obtain f where f: "f\<in>K->Y" and g: "\<forall>i\<in>K. \<langle>i,f`i\<rangle>\<in>?r"
    using mp[OF spec[OF c[unfolded choose_in_def]] t] by blast
  show ?thesis
  proof (rule bexI[OF _ f], rule ballI)
    fix i assume i: "i\<in>K"
    show "R(i,f`i)" using bspec[OF g i] by simp
  qed
qed

lemma choose_indexed:
  assumes c: "indexed_choice(K)" and a: "\<And>i. i\<in>K \<Longrightarrow> \<exists>y\<in>Y. R(i,y)"
  shows "\<exists>f\<in>K->Y. \<forall>i\<in>K. R(i,f`i)"
  by (rule choose_rows[OF spec[OF c[unfolded indexed_choice_def]] a])

text \<open>A single list for a rectangular array. No selection principle
  enters this reindexing.\<close>

lemma infinite_pair_list:
  assumes k: "InfCard(K)"
  shows "\<exists>h. h\<in>surj(K,K\<times>K)"
proof -
  obtain h where h: "h\<in>bij(K,K\<times>K)" using eqpoll_sym[OF InfCard_square_eqpoll[OF k]]
    unfolding eqpoll_def by blast
  show ?thesis by (rule exI, rule bij_is_surj[OF h])
qed

lemma first_on_list:
  assumes k: "Ord(K)" and a: "\<exists>j\<in>K. R(j)"
  shows "(\<mu> j. j\<in>K \<and> R(j))\<in>K \<and> R(\<mu> j. j\<in>K \<and> R(j))"
proof -
  obtain j where j: "j\<in>K" and p: "R(j)" using a by blast
  show ?thesis by (rule LeastI[where P="\<lambda>i. i\<in>K \<and> R(i)", OF conjI[OF j p] Ord_in_Ord[OF k j]])
qed

lemma flatten_rows:
  assumes h: "h\<in>surj(K,K\<times>K)" and g: "\<And>i j. \<lbrakk>i\<in>K; j\<in>K\<rbrakk> \<Longrightarrow> G(i,j)\<in>D"
  shows "\<exists>f\<in>K->D. \<forall>i\<in>K. \<forall>j\<in>K. \<exists>k\<in>K. f`k=G(i,j)"
proof -
  let ?f = "\<lambda>k\<in>K. G(fst(h`k),snd(h`k))"
  have f: "?f\<in>K->D"
  proof (rule lam_type)
    fix k assume k: "k\<in>K"
    have p: "h`k\<in>K\<times>K" by (rule apply_type[OF surj_is_fun[OF h] k])
    show "G(fst(h`k),snd(h`k))\<in>D" by (rule g, use p in auto)
  qed
  show ?thesis
  proof (rule bexI[OF _ f], intro ballI)
    fix i j assume i: "i\<in>K" and j: "j\<in>K"
    obtain k where k: "k\<in>K" and e: "h`k=\<langle>i,j\<rangle>"
      using h[unfolded surj_def] SigmaI[OF i j] by blast
    show "\<exists>k\<in>K. ?f`k=G(i,j)" by (rule bexI[OF _ k], simp add: k e)
  qed
qed

end
