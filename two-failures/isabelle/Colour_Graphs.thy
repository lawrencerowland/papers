section \<open>Finite two-colour assignments\<close>
theory Colour_Graphs imports Finite_Conflicts
begin

definition tokens :: "[i,i]\<Rightarrow>i" where
  "tokens(T,r) \<equiv> (T-{r})\<times>{0,1}"

definition consistent_bits :: "i\<Rightarrow>o" where
  "consistent_bits(p) \<equiv> \<forall>x. \<langle>x,0\<rangle>\<in>p \<longrightarrow> \<langle>x,1\<rangle>\<notin>p"

definition palettes :: "[i,i]\<Rightarrow>i" where
  "palettes(T,r) \<equiv> {p\<in>Fin(tokens(T,r)). consistent_bits(p)}"

definition seen :: "[i,i]\<Rightarrow>i" where
  "seen(r,p) \<equiv> cons(r,domain(p))"

definition clashes :: "i\<Rightarrow>i" where
  "clashes(p) \<equiv> {\<langle>fst(u), if snd(u)=0 then 1 else 0\<rangle>. u\<in>p}"

definition extends_both :: "[i,i,i]\<Rightarrow>o" where
  "extends_both(P,p,q) \<equiv> \<exists>u\<in>P. p\<subseteq>u \<and> q\<subseteq>u"

lemma graphD:
  assumes p: "p\<in>palettes(T,r)"
  shows "p\<in>Fin(tokens(T,r)) \<and> p\<subseteq>tokens(T,r) \<and> consistent_bits(p)"
  using p unfolding palettes_def by (blast dest: FinD)

lemma token_cases:
  assumes p: "p\<in>palettes(T,r)" and h: "a\<in>p"
  shows "\<exists>x\<in>T. x\<noteq>r \<and> (a=\<langle>x,0\<rangle> \<or> a=\<langle>x,1\<rangle>)"
  using subsetD[OF conjunct1[OF conjunct2[OF graphD[OF p]]] h] unfolding tokens_def by auto

lemma empty_palette: "0\<in>palettes(T,r)"
  by (simp add: palettes_def consistent_bits_def)

lemma finite_palette:
  assumes p: "p\<in>palettes(T,r)"
  shows "Finite(p)"
  using graphD[OF p] by (blast intro: Fin_into_Finite)

lemma finite_clashes:
  assumes p: "p\<in>palettes(T,r)"
  shows "Finite(clashes(p))"
  unfolding clashes_def by (rule Finite_RepFun[OF finite_palette[OF p]])

lemma seen_fin:
  assumes rr: "r\<in>T" and p: "p\<in>palettes(T,r)"
  shows "seen(r,p)\<in>Fin(T)"
proof -
  have "domain(p)\<subseteq>{fst(u). u\<in>p}" by (auto, rule_tac x="\<langle>x,y\<rangle>" in bexI, simp_all)
  then have "Finite(domain(p))"
    by (rule subset_Finite[OF _ Finite_RepFun[OF finite_palette[OF p]]])
  moreover have "domain(p)\<subseteq>T" using graphD[OF p] unfolding tokens_def by blast
  ultimately have "domain(p)\<in>Fin(T)" by (rule Finite_Fin)
  then show ?thesis unfolding seen_def by (rule Fin.consI[OF rr])
qed

lemma seen_mono:
  "p\<subseteq>q \<Longrightarrow> seen(r,p)\<subseteq>seen(r,q)"
  unfolding seen_def by blast

lemma seen_join:
  "seen(r,p\<union>q)=seen(r,p)\<union>seen(r,q)"
  unfolding seen_def by blast

lemma palette_part:
  assumes g: "q\<in>palettes(T,r)" and s: "p\<subseteq>q"
  shows "p\<in>palettes(T,r)"
  using g s unfolding palettes_def consistent_bits_def by (blast intro: Fin_subset)

lemma opposite_bits:
  assumes p: "p\<in>palettes(T,r)"
  shows "a\<in>clashes(p) \<longleftrightarrow> (\<exists>x. (\<langle>x,0\<rangle>\<in>p \<and> a=\<langle>x,1\<rangle>) \<or> (\<langle>x,1\<rangle>\<in>p \<and> a=\<langle>x,0\<rangle>))"
proof
  assume "a\<in>clashes(p)"
  then obtain u where u: "u\<in>p" "a=\<langle>fst(u), if snd(u)=0 then 1 else 0\<rangle>" unfolding clashes_def by blast
  show "\<exists>x. (\<langle>x,0\<rangle>\<in>p \<and> a=\<langle>x,1\<rangle>) \<or> (\<langle>x,1\<rangle>\<in>p \<and> a=\<langle>x,0\<rangle>)"
    using token_cases[OF p u(1)] u by auto
next
  assume "\<exists>x. (\<langle>x,0\<rangle>\<in>p \<and> a=\<langle>x,1\<rangle>) \<or> (\<langle>x,1\<rangle>\<in>p \<and> a=\<langle>x,0\<rangle>)"
  then show "a\<in>clashes(p)" unfolding clashes_def
    by (auto, rule_tac x="\<langle>x,0\<rangle>" in bexI, simp_all, rule_tac x="\<langle>x,1\<rangle>" in bexI, simp_all)
qed

lemma graph_union:
  assumes p: "p\<in>palettes(T,r)" and q: "q\<in>palettes(T,r)"
  shows "p\<union>q\<in>palettes(T,r) \<longleftrightarrow> q\<inter>clashes(p)=0"
proof -
  have f: "p\<union>q\<in>Fin(tokens(T,r))" using graphD[OF p] graphD[OF q] by auto
  have a: "consistent_bits(p)" "consistent_bits(q)" using graphD[OF p] graphD[OF q] by auto
  have m: "consistent_bits(p\<union>q) \<longleftrightarrow> q\<inter>clashes(p)=0"
  proof
    assume b: "consistent_bits(p\<union>q)"
    show "q\<inter>clashes(p)=0"
    proof (rule equals0I)
      fix u assume t: "u\<in>q\<inter>clashes(p)"
      have h: "u\<in>clashes(p)" using t by simp
      show False using iffD1[OF opposite_bits[OF p] h] t b unfolding consistent_bits_def by auto
    qed
  next
    assume b: "q\<inter>clashes(p)=0"
    have h: "\<And>u. u\<in>q \<Longrightarrow> u\<notin>clashes(p)" using b by blast
    show "consistent_bits(p\<union>q)"
    proof (unfold consistent_bits_def, intro allI impI notI)
      fix x assume h0: "\<langle>x,0\<rangle>\<in>p\<union>q" and h1: "\<langle>x,1\<rangle>\<in>p\<union>q"
      have u: "\<langle>x,0\<rangle>\<in>q \<Longrightarrow> \<langle>x,1\<rangle>\<notin>p" using h[of "\<langle>x,0\<rangle>"] opposite_bits[OF p, of "\<langle>x,0\<rangle>"] by auto
      have v: "\<langle>x,1\<rangle>\<in>q \<Longrightarrow> \<langle>x,0\<rangle>\<notin>p" using h[of "\<langle>x,1\<rangle>"] opposite_bits[OF p, of "\<langle>x,1\<rangle>"] by auto
      show False using a u v h0 h1 unfolding consistent_bits_def by blast
    qed
  qed
  show ?thesis using f m unfolding palettes_def by simp
qed

text \<open>These two results apply to every dense subset, even one
  whose conditions have no specified way to merge.\<close>

lemma common_colour:
  assumes s: "P\<subseteq>palettes(T,r)"
    and d: "\<And>u. u\<in>palettes(T,r) \<Longrightarrow> \<exists>v\<in>P. u\<subseteq>v"
    and p: "p\<in>P" and q: "q\<in>P"
  shows "extends_both(P,p,q) \<longleftrightarrow> q\<inter>clashes(p)=0"
proof -
  note iff = graph_union[OF subsetD[OF s p] subsetD[OF s q]]
  show ?thesis
  proof
    assume "extends_both(P,p,q)"
    then obtain u where u: "u\<in>P" "p\<subseteq>u" "q\<subseteq>u" unfolding extends_both_def by blast
    have "p\<union>q\<subseteq>u" using u by blast
    then show "q\<inter>clashes(p)=0" by (rule iffD1[OF iff palette_part[OF subsetD[OF s u(1)]]])
  next
    assume a: "q\<inter>clashes(p)=0"
    obtain v where v: "v\<in>P" "p\<union>q\<subseteq>v" using d[OF iffD2[OF iff a]] by blast
    show "extends_both(P,p,q)" unfolding extends_both_def by (rule bexI[OF _ v(1)], use v in blast)
  qed
qed

theorem dense_thinning:
  assumes c: "indexed_choice(nat)" and s: "P\<subseteq>palettes(T,r)"
    and d: "\<And>u. u\<in>palettes(T,r) \<Longrightarrow> \<exists>v\<in>P. u\<subseteq>v"
  shows "thinning(nat,P,\<lambda>p q. extends_both(P,p,q))"
proof (unfold thinning_def, intro ballI impI)
  fix D assume w: "D\<in>Pow(P)" and a: "hits_all(P,D,\<lambda>p q. extends_both(P,p,q))"
  have h: "hits_all(P,D,\<lambda>p q. q\<inter>clashes(p)=0)"
  proof (unfold hits_all_def, rule ballI)
    fix p assume p: "p\<in>P"
    obtain v where v: "v\<in>D" "extends_both(P,p,v)" using bspec[OF a[unfolded hits_all_def] p] by blast
    have u: "v\<in>P" using v(1) w by blast
    show "\<exists>v\<in>D. v\<inter>clashes(p)=0" by (rule bexI[OF _ v(1)], rule iffD1[OF common_colour[OF s d p u] v(2)])
  qed
  obtain p where p: "p\<in>P" using d[OF empty_palette] by blast
  obtain x where x: "x\<in>D" using h p unfolding hits_all_def by blast
  have f: "\<forall>u\<in>D. Finite(u)" using w s finite_palette[where T=T and r=r] by blast
  have g: "\<And>t. t\<in>P \<Longrightarrow> Finite(clashes(t))" using s finite_clashes[where T=T and r=r] by blast
  obtain l where l: "l\<in>nat->D" "\<forall>t\<in>P. \<exists>i\<in>nat. l`i\<inter>clashes(t)=0"
    using countable_replies[where B=clashes, OF c x f g h] unfolding short_list_def by blast
  show "short_list(nat,P,D,\<lambda>p q. extends_both(P,p,q))"
  proof (unfold short_list_def, rule bexI[OF _ l(1)], rule ballI)
    fix t assume t: "t\<in>P"
    obtain i where i: "i\<in>nat" "l`i\<inter>clashes(t)=0" using bspec[OF l(2) t] by blast
    have u: "l`i\<in>P" using apply_type[OF l(1) i(1)] w by blast
    show "\<exists>i\<in>nat. extends_both(P,t,l`i)"
      by (rule bexI[OF _ i(1)], rule iffD2[OF common_colour[OF s d t u] i(2)])
  qed
qed

end
