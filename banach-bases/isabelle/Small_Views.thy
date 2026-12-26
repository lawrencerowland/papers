theory Small_Views
 imports Finite_Ranks
begin

section \<open>Hartogs gives an equal pair of readings\<close>


definition same_readings :: "[i,i\<Rightarrow>i]\<Rightarrow>i" where
  "same_readings(K,F) \<equiv> {q\<in>K\<times>K. fst(q)\<noteq>snd(q) \<and> F(fst(q))=F(snd(q))}"

lemma same_nonempty:
  fixes F :: "i\<Rightarrow>i"
  assumes k: "\<not>(K \<lesssim> D)" and t: "\<And>i. i\<in>K \<Longrightarrow> F(i)\<in>D"
  shows "same_readings(K,F)\<noteq>0"
proof
  assume z: "same_readings(K,F)=0"
  have i: "(\<lambda>a\<in>K. F(a))\<in>inj(K,D)"
  proof (unfold inj_def, rule CollectI, rule lam_type, rule t, assumption, intro ballI impI)
    fix a b assume a: "a\<in>K" and b: "b\<in>K" and h: "(\<lambda>a\<in>K. F(a))`a=(\<lambda>a\<in>K. F(a))`b"
    have e: "F(a)=F(b)" using h by (simp only: beta[OF a] beta[OF b])
    show "a=b"
    proof (rule ccontr)
      assume n: "a\<noteq>b"
      have "\<langle>a,b\<rangle>\<in>same_readings(K,F)" unfolding same_readings_def
        by (rule CollectI[OF SigmaI[OF a b]], simp only: fst_conv snd_conv, rule conjI[OF n e])
      then show False by (simp add: z)
    qed
  qed
  have "K \<lesssim> D" unfolding lepoll_def using i by blast
  with k show False by contradiction
qed

definition pair_order :: "i\<Rightarrow>i" where "pair_order(K) \<equiv> rmult(K,Memrel(K),K,Memrel(K))"
definition get_pair :: "[i,i\<Rightarrow>i]\<Rightarrow>i" where
  "get_pair(K,F) \<equiv> earliest(pair_order(K),same_readings(K,F))"

lemma get_pair_law:
  fixes F :: "i\<Rightarrow>i"
  assumes o: "Ord(K)" and k: "\<not>(K \<lesssim> D)" and t: "\<And>i. i\<in>K \<Longrightarrow> F(i)\<in>D"
  shows "get_pair(K,F)\<in>K\<times>K \<and> fst(get_pair(K,F))\<noteq>snd(get_pair(K,F)) \<and>
    F(fst(get_pair(K,F)))=F(snd(get_pair(K,F)))"
proof -
  have w: "well_ord(K\<times>K,pair_order(K))" unfolding pair_order_def
    by (rule well_ord_rmult[OF well_ord_Memrel[OF o] well_ord_Memrel[OF o]])
  have s: "same_readings(K,F)\<subseteq>K\<times>K" unfolding same_readings_def by (rule Collect_subset)
  have h: "get_pair(K,F)\<in>same_readings(K,F)"
    unfolding get_pair_def by (rule earliest_in[OF w s same_nonempty[OF k t]])
  show ?thesis by (rule conjI, rule subsetD[OF s h], rule CollectD2[OF h[unfolded same_readings_def]])
qed

section \<open>Ranking the first occurrences of a small family of values\<close>

lemma ord_below_jump:
  assumes a: "Ord(A)" and i: "A \<lesssim> D"
  shows "A\<in>jump_cardinal(D)"
proof -
  let ?j = "jump_cardinal(D)"
  have "\<not>(?j\<subseteq>A)" by (rule notI, rule notE[OF no_injection_jump], rule lepoll_trans[OF _ i], rule subset_imp_lepoll, assumption)
  thus ?thesis using Ord_linear[OF a Ord_jump_cardinal, of D] OrdmemD[OF _ a] by blast
qed

lemma finite_into_nat:
  assumes s: "Finite(S)"
  shows "S \<lesssim> nat"
proof -
  obtain n where n: "n\<in>nat" and f: "S\<approx>n" using s unfolding Finite_def by blast
  show ?thesis by (rule lepoll_trans[OF eqpoll_imp_lepoll[OF f] subset_imp_lepoll[OF OrdmemD[OF n Ord_nat]]])
qed

lemma fn_small:
  assumes s: "Finite(S)"
  shows "(S -> Y) \<lesssim> Pow(nat\<times>Y)"
proof -
  obtain p where p: "p\<in>inj(S,nat)" using finite_into_nat[OF s] unfolding lepoll_def by blast
  let ?f="\<lambda>x. {\<langle>p`a,x`a\<rangle>. a\<in>S}"
  have ok: "\<And>x. x\<in>S -> Y \<Longrightarrow> ?f(x)\<in>Pow(nat\<times>Y)"
    by (rule PowI, rule subsetI, erule RepFunE, hypsubst, rule SigmaI,
        rule apply_type[OF inj_is_fun[OF p]], assumption, rule apply_type, assumption+)
  have i: "(\<lambda>x\<in>S -> Y. ?f(x))\<in>inj(S -> Y,Pow(nat\<times>Y))"
  proof (unfold inj_def, rule CollectI, rule lam_type, rule ok, assumption, intro ballI impI)
    fix x y assume x: "x\<in>S -> Y" and y: "y\<in>S -> Y"
      and e: "(\<lambda>x\<in>S -> Y. ?f(x))`x=(\<lambda>x\<in>S -> Y. ?f(x))`y"
    have eq: "?f(x)=?f(y)" using e by (simp only: beta[OF x] beta[OF y])
    show "x=y"
    proof (rule fun_extension[OF x y])
      fix a assume a: "a\<in>S"
      have t: "\<langle>p`a,x`a\<rangle>\<in>?f(y)" by (subst eq[symmetric], rule RepFunI[OF a])
      obtain b where b: "b\<in>S" and k: "p`a=p`b" and h: "x`a=y`b" using t by blast
      have "a=b" by (rule inj_apply_equality[OF p k a b])
      with h show "x`a=y`a" by simp
    qed
  qed
  show ?thesis unfolding lepoll_def using i by blast
qed

definition first_copy :: "[i,i\<Rightarrow>i,i]\<Rightarrow>i" where
  "first_copy(J,F,g) \<equiv> earliest(Memrel(J),{t\<in>J. F(t)=F(g)})"
definition firsts_set :: "[i,i\<Rightarrow>i]\<Rightarrow>i" where
  "firsts_set(J,F) \<equiv> {first_copy(J,F,g). g\<in>J}"
definition view_index :: "[i,i\<Rightarrow>i,i]\<Rightarrow>i" where
  "view_index(J,F,g) \<equiv> ordermap(firsts_set(J,F),Memrel(J))`first_copy(J,F,g)"

lemma first_copy_ok:
  assumes j: "Ord(J)" and g: "g\<in>J"
  shows "first_copy(J,F,g)\<in>J \<and> F(first_copy(J,F,g))=F(g)"
  unfolding first_copy_def by (rule earliest_where[OF well_ord_Memrel[OF j]], rule bexI[OF _ g], rule refl)

lemma firsts_wo:
  assumes j: "Ord(J)"
  shows "well_ord(firsts_set(J,F),Memrel(J))"
  unfolding firsts_set_def by (rule well_ord_subset[OF well_ord_Memrel[OF j]], rule subsetI, erule RepFunE,
       hypsubst, rule conjunct1[OF first_copy_ok[OF j]], assumption)

lemma firsts_small:
  fixes F :: "i\<Rightarrow>i"
  assumes j: "Ord(J)" and ok: "\<And>g. g\<in>J \<Longrightarrow> F(g)\<in>W"
  shows "firsts_set(J,F) \<lesssim> W"
proof -
  let ?d="\<lambda>v. earliest(Memrel(J),{t\<in>J. F(t)=v})"
  let ?P="firsts_set(J,F)"
  have i: "(\<lambda>g\<in>?P. F(g))\<in>inj(?P,W)"
  proof (rule lam_injective[where d="?d"])
    fix g assume g: "g\<in>?P"
    obtain a where a: "a\<in>J" and q: "g=first_copy(J,F,a)" using g unfolding firsts_set_def by blast
    show "F(g)\<in>W" by (rule ok, subst q, rule conjunct1[OF first_copy_ok[OF j a]])
  next
    fix g assume g: "g\<in>?P"
    obtain a where a: "a\<in>J" and q: "g=first_copy(J,F,a)" using g unfolding firsts_set_def by blast
    have e: "F(g)=F(a)" by (subst q, rule conjunct2[OF first_copy_ok[OF j a]])
    show "?d(F(g))=g" by (simp only: e, rule sym, rule q[unfolded first_copy_def])
  qed
  show ?thesis unfolding lepoll_def using i by blast
qed

lemma in_firsts:
  "g\<in>J \<Longrightarrow> first_copy(J,F,g)\<in>firsts_set(J,F)"
  unfolding firsts_set_def by (rule RepFunI, assumption)

lemma view_size:
  fixes F :: "i\<Rightarrow>i"
  assumes j: "Ord(J)" and ok: "\<And>g. g\<in>J \<Longrightarrow> F(g)\<in>W" and d: "W \<lesssim> D" and g: "g\<in>J"
  shows "view_index(J,F,g)\<in>jump_cardinal(D)"
proof -
  let ?P="firsts_set(J,F)"
  note w=firsts_wo[where F=F, OF j] and a=in_firsts[where F=F, OF g]
  note b=ordermap_bij[OF w]
  have ord: "ordertype(?P,Memrel(J))\<in>jump_cardinal(D)"
    by (rule ord_below_jump[OF Ord_ordertype[OF w]], rule lepoll_trans[OF _ d],
        rule lepoll_trans[OF _ firsts_small[OF j ok]], rule eqpoll_imp_lepoll[OF eqpoll_sym[OF bij_imp_eqpoll[OF b]]])
  have v: "view_index(J,F,g)\<in>ordertype(?P,Memrel(J))"
    unfolding view_index_def by (rule apply_type[OF bij_is_fun[OF b] a])
  show ?thesis by (rule subsetD[OF OrdmemD[OF ord Ord_jump_cardinal] v])
qed

lemma view_equal:
  fixes F :: "i\<Rightarrow>i"
  assumes j: "Ord(J)" and g: "g\<in>J" and h: "h\<in>J" and e: "view_index(J,F,g)=view_index(J,F,h)"
  shows "F(g)=F(h)"
proof -
  have q: "first_copy(J,F,g)=first_copy(J,F,h)"
    by (rule inj_apply_equality[OF bij_is_inj[OF ordermap_bij[OF firsts_wo[OF j]]]
          e[unfolded view_index_def] in_firsts[OF g] in_firsts[OF h]])
  have "F(g)=F(first_copy(J,F,g))" by (rule sym, rule conjunct2[OF first_copy_ok[OF j g]])
  also have "...=F(first_copy(J,F,h))" by (simp only: q)
  also have "...=F(h)" by (rule conjunct2[OF first_copy_ok[OF j h]])
  finally show ?thesis .
qed

end
