theory Finite_Ranks
 imports Ordered_Tests
begin

section \<open>A Hartogs bound\<close>

lemma no_injection_jump: "\<not> (jump_cardinal(K) \<lesssim> K)"
proof
  let ?j = "jump_cardinal(K)"
  assume bad: "?j \<lesssim> K"
  obtain f where f: "f\<in>inj(?j,K)" using bad unfolding lepoll_def by blast
  let ?X = "range(f)"
  let ?r = "rvimage(?X,converse(f),Memrel(?j))"
  have b: "converse(f)\<in>bij(?X,?j)" by (rule bij_converse_bij[OF inj_bij_range[OF f]])
  have s: "?X\<subseteq>K" using fun_is_rel[OF inj_is_fun[OF f]] by blast
  have t: "?r\<subseteq>K\<times>K" by (rule subset_trans[OF rvimage_type], use s in blast)
  note w=well_ord_Memrel[OF Ord_jump_cardinal, of K]
  have h: "well_ord(?X,?r)" by (rule well_ord_rvimage[OF bij_is_inj[OF b] w])
  have a: "ordertype(?X,?r)=?j" by (rule trans[OF bij_ordertype_vimage[OF b w] ordertype_Memrel[OF Ord_jump_cardinal]])
  have "?j\<in>jump_cardinal(K)" by (rule iffD2[OF jump_cardinal_iff], rule exI[where x="?r"], rule exI[where x="?X"], intro conjI t s h sym[OF a])
  then show False by (rule mem_irrefl)
qed

definition distinguishing_test :: "[i,i,i,i]\<Rightarrow>i" where
  "distinguishing_test(A,r,S,x) \<equiv> earliest(r,{t\<in>tests(A). isolates(t,S,x)})"

definition test_ranks :: "[i,i,i]\<Rightarrow>i" where
  "test_ranks(A,r,S) \<equiv> {distinguishing_test(A,r,S,x). x\<in>S}"

lemma dist_ok:
  assumes w: "well_ord(tests(A),r)" and s: "S\<in>Fin(Pow(A))" and x: "x\<in>S"
  shows "distinguishing_test(A,r,S,x)\<in>tests(A) \<and> isolates(distinguishing_test(A,r,S,x),S,x)"
  unfolding distinguishing_test_def by (rule earliest_where[OF w], rule test_exists[OF s x])

lemma tr_wo:
  assumes w: "well_ord(tests(A),r)" and s: "S\<in>Fin(Pow(A))"
  shows "well_ord(test_ranks(A,r,S),r)"
  unfolding test_ranks_def by (rule well_ord_subset[OF w], rule subsetI, erule RepFunE, hypsubst,
       rule conjunct1[OF dist_ok[OF w s]], assumption)

lemma test_min_member:
  assumes w: "well_ord(tests(A),r)" and s: "S\<in>Fin(Pow(A))" and n: "S\<noteq>0"
  shows "\<exists>!x. x\<in>S \<and> distinguishing_test(A,r,S,x)=earliest(r,test_ranks(A,r,S))"
proof -
  have z: "test_ranks(A,r,S)\<noteq>0" using n unfolding test_ranks_def by blast
  have m: "earliest(r,test_ranks(A,r,S))\<in>test_ranks(A,r,S)"
    by (rule earliest_in[OF tr_wo[OF w s] subset_refl z])
  have m1: "earliest(r,test_ranks(A,r,S))\<in>{distinguishing_test(A,r,S,x). x\<in>S}"
    using m unfolding test_ranks_def .
  obtain a where a: "a\<in>S" and e0: "earliest(r,test_ranks(A,r,S))=distinguishing_test(A,r,S,a)"
    by (rule RepFunE[OF m1], assumption)
  note e=sym[OF e0]
  show ?thesis
  proof (rule ex1I[where a=a], rule conjI[OF a e])
    fix x assume x: "x\<in>S \<and> distinguishing_test(A,r,S,x)=earliest(r,test_ranks(A,r,S))"
    have h: "isolates(earliest(r,test_ranks(A,r,S)),S,x)" using conjunct2[OF dist_ok[OF w s conjunct1[OF x]]]
      by (simp only: conjunct2[OF x])
    have k: "isolates(earliest(r,test_ranks(A,r,S)),S,a)" using conjunct2[OF dist_ok[OF w s a]] by (simp only: e)
    show "x=a" by (rule iso_unique[OF h k])
  qed
qed

definition test_pick :: "[i,i,i]\<Rightarrow>i" where
  "test_pick(A,r,S) \<equiv> (THE x. x\<in>S \<and> distinguishing_test(A,r,S,x)=earliest(r,test_ranks(A,r,S)))"

lemma test_pick_in:
  assumes w: "well_ord(tests(A),r)" and s: "S\<in>Fin(Pow(A))" and n: "S\<noteq>0"
  shows "test_pick(A,r,S)\<in>S"
  unfolding test_pick_def by (rule conjunct1[OF theI[OF test_min_member[OF w s n]]])

end
