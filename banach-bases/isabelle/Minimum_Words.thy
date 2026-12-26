theory Minimum_Words
 imports Consensus
begin

section \<open>A single natural allowance at each word gives a finite-change selector\<close>

definition economical :: "[i,i]\<Rightarrow>i" where
 "economical(A,h) \<equiv> {x\<in>A. \<forall>y\<in>A. h`x \<le> h`y}"

definition length_bound :: "[i,i,i]\<Rightarrow>o" where
 "length_bound(I,D,h) \<equiv> h\<in>(I -> D) -> nat \<and>
    (\<forall>x\<in>I -> D. \<forall>y\<in>chart(I,D,x). mismatch(I,x,y) \<lesssim> (h`x #+ h`y))"

definition best_for :: "[i,i,i,i]\<Rightarrow>i" where
 "best_for(I,D,h,x) \<equiv> optimal(I,D,x,economical(chart(I,D,x),h))"

definition short_answer :: "[i,i,i,i]\<Rightarrow>i" where
 "short_answer(I,D,h,z) \<equiv> (\<lambda>x\<in>I -> D. consensus(I,D,best_for(I,D,h,x),z))"

definition word_selector :: "[i,i,i]\<Rightarrow>o" where
 "word_selector(I,D,f) \<equiv> f\<in>(I -> D) -> (I -> D) \<and>
   (\<forall>x\<in>I -> D. f`x\<in>chart(I,D,x)) \<and>
   (\<forall>x\<in>I -> D. \<forall>y\<in>chart(I,D,x). f`x=f`y)"

lemma chart_word: "x\<in>chart(I,D,u) \<Longrightarrow> x\<in>I -> D"
 unfolding chart_def by blast

lemma cheap_word:
 assumes u: "u\<in>I -> D" and h: "h\<in>(I -> D) -> nat"
 shows "\<exists>v. v\<in>economical(chart(I,D,u),h)"
proof -
  let ?A = "chart(I,D,u)"
  let ?T = "{h`x. x\<in>?A}"
  have nat: "\<And>x. x\<in>?A \<Longrightarrow> h`x\<in>nat" by (rule apply_type[OF h], rule chart_word, assumption)
  have sub: "?T\<subseteq>nat" using nat by blast
  have ne: "?T\<noteq>0" using self_chart[OF u] by blast
  obtain k where k: "first(k,?T,Memrel(nat))"
    using well_ord_imp_ex1_first[OF well_ord_Memrel[OF Ord_nat] sub ne] by blast
  obtain v where at: "v\<in>?A" and vk: "k=h`v" using first_is_elem[OF k] by blast
  have low: "\<forall>y\<in>?A. h`v \<le> h`y"
  proof (rule ballI)
    fix y assume y: "y\<in>?A"
    have gt: "h`y\<in>?T" by (rule RepFunI[OF y])
    have o: "Ord(h`y)" by (rule nat_into_Ord[OF nat[OF y]])
    show "h`v \<le> h`y"
    proof (cases "h`y=k")
      case True thus ?thesis using vk o by simp
    next
      case False
      have pair: "\<langle>k,h`y\<rangle>\<in>Memrel(nat)" using k gt False unfolding first_def by blast
      hence "k\<in>h`y" by simp
      thus ?thesis using o vk unfolding le_iff lt_def by auto
    qed
  qed
  show ?thesis unfolding economical_def by (rule exI[where x=v], rule CollectI, rule at, rule low)
qed

lemma short_in_class:
 assumes u: "u\<in>I -> D" and h: "length_bound(I,D,h)" and z: "z\<in>D"
 shows "consensus(I,D,best_for(I,D,h,u),z)\<in>chart(I,D,u)"
proof -
  let ?A = "chart(I,D,u)"
  let ?S = "economical(?A,h)"
  have ht: "h\<in>(I -> D) -> nat" using h unfolding length_bound_def by blast
  obtain v where v: "v\<in>?S" using cheap_word[OF u ht] by blast
  have s: "?S\<subseteq>?A" unfolding economical_def by blast
  have vv: "v\<in>?A" by (rule subsetD[OF s v])
  have k: "h`v\<in>nat" by (rule apply_type[OF ht chart_word[OF vv]])
  have low: "\<And>w. w\<in>?S \<Longrightarrow> h`w \<le> h`v" using vv unfolding economical_def by blast
  have diam: "\<And>x y. \<lbrakk>x\<in>?S; y\<in>?S\<rbrakk> \<Longrightarrow> mismatch(I,x,y) \<lesssim> (h`v #+ h`v)"
  proof -
    fix x y assume x: "x\<in>?S" and y: "y\<in>?S"
    have xt: "x\<in>?A" and yt: "y\<in>?A" using x y s by blast+
    have tx: "x\<in>I -> D" by (rule chart_word[OF xt])
    have close: "y\<in>chart(I,D,x)" by (rule in_chart_again[OF xt yt])
    have first: "mismatch(I,x,y) \<lesssim> (h`x #+ h`y)" using h tx close unfolding length_bound_def by (blast 7)
    have le: "h`x #+ h`y \<le> h`v #+ h`v" by (rule add_le_mono[OF low[OF x] low[OF y] k k])
    show "mismatch(I,x,y) \<lesssim> (h`v #+ h`v)"
      by (rule lepoll_trans[OF first subset_imp_lepoll[OF le_imp_subset[OF le]]])
  qed
  show ?thesis unfolding best_for_def
    by (rule consensus_in_class[OF s v _ z diam u], rule add_type)
qed

theorem heights_select_words:
 assumes h: "length_bound(I,D,h)" and z: "z\<in>D"
 shows "word_selector(I,D,short_answer(I,D,h,z))"
proof -
  let ?W = "I -> D"
  let ?f = "short_answer(I,D,h,z)"
  have good: "\<And>x. x\<in>?W \<Longrightarrow> consensus(I,D,best_for(I,D,h,x),z)\<in>chart(I,D,x)"
    by (rule short_in_class[OF _ h z], assumption)
  have typed: "?f\<in>?W -> ?W" unfolding short_answer_def by (rule lam_type, rule chart_word, rule good, assumption)
  have yes: "\<forall>x\<in>?W. ?f`x\<in>chart(I,D,x)" unfolding short_answer_def by (simp add: good)
  have same: "\<forall>x\<in>?W. \<forall>y\<in>chart(I,D,x). ?f`x=?f`y"
  proof (intro ballI)
    fix x y assume x: "x\<in>?W" and y: "y\<in>chart(I,D,x)"
    have ty: "y\<in>?W" by (rule chart_word[OF y])
    have eq: "chart(I,D,x)=chart(I,D,y)" by (rule same_chart[OF x y])
    have both: "best_for(I,D,h,x)=best_for(I,D,h,y)"
      unfolding best_for_def by (simp only: eq same_optimal[OF eq])
    show "?f`x=?f`y" unfolding short_answer_def by (simp add: x ty both)
  qed
  show ?thesis unfolding word_selector_def by (rule conjI[OF typed conjI[OF yes same]])
qed

end
