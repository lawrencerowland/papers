section \<open>Compressing ordinal families of requests\<close>
theory Counting_Changes imports Moved_Samples Collect_Lists
begin

lemma bounded_subset:
  assumes k: "Card(K)" and i: "Ord(I)" and s: "S\<subseteq>I" and n: "inj(csucc(K),S)=0"
  shows "S \<lesssim> K"
proof -
  obtain r where r: "well_ord(S,r)"
    using lepoll_well_ord[OF subset_imp_lepoll[OF s] well_ord_Memrel[OF i]] by blast
  have e: "|S| \<approx> S" by (rule well_ord_cardinal_eqpoll[OF r])
  have b: "\<not>csucc(K) \<le> |S|"
  proof
    assume a: "csucc(K) \<le> |S|"
    have "csucc(K) \<lesssim> S" by (rule lepoll_eq_trans[OF le_imp_lepoll[OF a] e])
    then have j: "inj(csucc(K),S)\<noteq>0" unfolding lepoll_def by blast
    show False by (rule notE[OF j n])
  qed
  have w: "|S| < csucc(K)"
    by (rule iffD1[OF not_le_iff_lt[OF Card_is_Ord[OF Card_csucc[OF Card_is_Ord[OF k]]] Ord_cardinal] b])
  have h: "|S| \<le> K" by (rule iffD1[OF Card_lt_csucc_iff[OF Card_cardinal k] w])
  show ?thesis by (rule eq_lepoll_trans[OF eqpoll_sym[OF e] le_imp_lepoll[OF h]])
qed

lemma reduce_list:
  assumes s: "short_list(K,A,D,M)" and a: "B\<subseteq>A"
  shows "short_list(K,B,D,M)"
  using s a unfolding short_list_def by blast

lemma collect_small:
  assumes k: "InfCard(K)" and c: "indexed_choice(K)" and d: "d\<in>D"
    and l: "S \<lesssim> K" and a: "\<And>t. t\<in>T \<Longrightarrow> \<exists>i\<in>S. H(i,t)"
    and h: "\<And>i. i\<in>S \<Longrightarrow> short_list(K,{t\<in>T. H(i,t)},D,M)"
  shows "short_list(K,T,D,M)"
proof -
  obtain f where f: "f\<in>inj(S,K)" using l unfolding lepoll_def by blast
  let ?L = "\<lambda>j t. \<exists>i\<in>S. f`i=j \<and> H(i,t)"
  show ?thesis
  proof (rule collect_indexed[where A="?L", OF k c])
    fix t assume t: "t\<in>T"
    obtain i where i: "i\<in>S" "H(i,t)" using a[OF t] by blast
    show "\<exists>j\<in>K. ?L(j,t)" by (rule bexI[OF _ apply_type[OF inj_is_fun[OF f] i(1)]], use i in blast)
  next
    fix j assume j: "j\<in>K"
    let ?B = "{t\<in>T. ?L(j,t)}"
    show "short_list(K,?B,D,M)"
    proof (cases "\<exists>i\<in>S. f`i=j")
      case True
      then obtain i where i: "i\<in>S" "f`i=j" by blast
      have b: "?B\<subseteq>{t\<in>T. H(i,t)}"
      proof
        fix t assume t: "t\<in>?B"
        obtain w where w: "w\<in>S" "f`w=j" "H(w,t)" using t by blast
        have g: "w=i" by (rule inj_apply_equality[OF f trans[OF w(2) sym[OF i(2)]] w(1) i(1)])
        have "H(i,t)" by (subst sym[OF g], rule w(3))
        then show "t\<in>{t\<in>T. H(i,t)}" using t by blast
      qed
      show ?thesis by (rule reduce_list[OF h[OF i(1)] b])
    next
      case False
      have g: "(\<lambda>j\<in>K. d)\<in>K->D" by (rule lam_type, rule d)
      show ?thesis by (unfold short_list_def, rule bexI[OF _ g], use False in blast)
    qed
  qed
qed

theorem collect_changes:
  assumes k: "InfCard(K)" and c: "indexed_choice(K)" and z: "indexed_choice(csucc(K))"
    and d: "d\<in>D" and s: "T\<subseteq>P" and i: "Ord(I)" and e: "\<And>i. i\<in>I \<Longrightarrow> A(i)\<subseteq>P"
    and b: "\<And>x y. \<lbrakk>x\<in>P; y\<in>P; M(x,y)\<rbrakk> \<Longrightarrow> M(y,x)"
    and r: "joint_refinement(P,M)" and l: "no_long_antichain(csucc(K),P,M)"
    and a: "\<And>t. t\<in>T \<Longrightarrow> \<exists>i\<in>I. touches(t,A(i),M)"
    and h: "\<And>i. i\<in>I \<Longrightarrow> short_list(K,{t\<in>T. touches(t,A(i),M)},D,M)"
  shows "short_list(K,T,D,M)"
proof -
  let ?S = "changes(P,I,A,M)"
  have x: "?S\<subseteq>I" unfolding changes_def by blast
  have n: "?S \<lesssim> K" by (rule bounded_subset[OF InfCard_is_Card[OF k] i x short_changes[OF i e b r z l]])
  show ?thesis
  proof (rule collect_small[where H="\<lambda>j t. touches(t,A(j),M)", OF k c d n])
    fix t assume t: "t\<in>T"
    obtain v where v: "v\<in>I" "enters_at(t,v,A,M)" using first_stage[OF i a[OF t]] by blast
    have g: "v\<in>?S" using v subsetD[OF s t] unfolding changes_def by blast
    show "\<exists>j\<in>?S. touches(t,A(j),M)" by (rule bexI[OF _ g], use v(2) in \<open>unfold enters_at_def, blast\<close>)
  next
    fix j assume j: "j\<in>?S"
    show "short_list(K,{t\<in>T. touches(t,A(j),M)},D,M)" by (rule h[OF subsetD[OF x j]])
  qed
qed

end
