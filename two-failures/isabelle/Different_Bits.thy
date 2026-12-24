section \<open>Density does not conceal any duplicate conditions\<close>
theory Different_Bits imports Tree_Demands
begin

definition separates_colours :: "i\<Rightarrow>o" where
  "separates_colours(P) \<equiv> \<forall>p\<in>P. \<forall>q\<in>P. \<not>q\<subseteq>p \<longrightarrow> (\<exists>v\<in>P. p\<subseteq>v \<and> \<not>extends_both(P,v,q))"

lemma set_opposite:
  assumes p: "p\<in>palettes(T,r)" and x: "x\<in>T" "x\<noteq>r" and m: "b=0 \<or> b=1" and v: "\<langle>x,b\<rangle>\<notin>p"
  shows "\<exists>u\<in>palettes(T,r). p\<subseteq>u \<and> (\<forall>z\<in>palettes(T,r). u\<subseteq>z \<longrightarrow> \<langle>x,b\<rangle>\<notin>z)"
proof -
  let ?j = "if b=0 then 1 else 0"
  let ?q = "cons(\<langle>x,?j\<rangle>,p)"
  have h: "\<langle>x,?j\<rangle>\<in>tokens(T,r)" using x m by (auto simp: tokens_def)
  have f: "?q\<in>Fin(tokens(T,r))" by (rule Fin.consI[OF h conjunct1[OF graphD[OF p]]])
  have c: "consistent_bits(?q)" using conjunct2[OF conjunct2[OF graphD[OF p]]] m v
    by (auto simp: consistent_bits_def)
  have a: "?q\<in>palettes(T,r)" using f c unfolding palettes_def by simp
  have l: "\<forall>z\<in>palettes(T,r). ?q\<subseteq>z \<longrightarrow> \<langle>x,b\<rangle>\<notin>z"
  proof (intro ballI impI)
    fix z assume z: "z\<in>palettes(T,r)" and u: "?q\<subseteq>z"
    have j: "\<langle>x,?j\<rangle>\<in>z" using u by blast
    show "\<langle>x,b\<rangle>\<notin>z" using m j conjunct2[OF conjunct2[OF graphD[OF z]]]
      unfolding consistent_bits_def by auto
  qed
  show ?thesis by (rule bexI[OF _ a], rule conjI[OF _ l], blast)
qed

theorem dense_separates:
  assumes s: "P\<subseteq>palettes(T,r)"
    and d: "\<And>u. u\<in>palettes(T,r) \<Longrightarrow> \<exists>v\<in>P. u\<subseteq>v"
  shows "separates_colours(P)"
proof (unfold separates_colours_def, intro ballI impI)
  fix p q assume p: "p\<in>P" and q: "q\<in>P" and h: "\<not>q\<subseteq>p"
  obtain a where a: "a\<in>q" "a\<notin>p" using h by blast
  obtain x where x: "x\<in>T" "x\<noteq>r" and v: "a=\<langle>x,0\<rangle> \<or> a=\<langle>x,1\<rangle>"
    using token_cases[OF subsetD[OF s q] a(1)] by blast
  obtain b where b: "b=0 \<or> b=1" "a=\<langle>x,b\<rangle>" using v by blast
  have y: "\<langle>x,b\<rangle>\<notin>p" "\<langle>x,b\<rangle>\<in>q" using a b(2) by auto
  obtain u where u: "u\<in>palettes(T,r)" "p\<subseteq>u" "\<forall>z\<in>palettes(T,r). u\<subseteq>z \<longrightarrow> \<langle>x,b\<rangle>\<notin>z"
    using set_opposite[OF subsetD[OF s p] x b(1) y(1)] by blast
  obtain k where k: "k\<in>P" "u\<subseteq>k" using d[OF u(1)] by blast
  have w: "\<not>extends_both(P,k,q)"
  proof
    assume "extends_both(P,k,q)"
    then obtain z where z: "z\<in>P" "k\<subseteq>z" "q\<subseteq>z" unfolding extends_both_def by blast
    have "\<langle>x,b\<rangle>\<notin>z" by (rule mp[OF bspec[OF u(3) subsetD[OF s z(1)]] subset_trans[OF k(2) z(2)]])
    then show False using subsetD[OF z(3) y(2)] by simp
  qed
  show "\<exists>v\<in>P. p\<subseteq>v \<and> \<not>extends_both(P,v,q)"
    by (rule bexI[OF _ k(1)], rule conjI[OF subset_trans[OF u(2) k(2)] w])
qed

end
