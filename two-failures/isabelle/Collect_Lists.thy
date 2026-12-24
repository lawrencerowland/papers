section \<open>Assembling the lists\<close>
theory Collect_Lists imports Covers
begin

lemma collect_supplied:
  assumes k: "InfCard(K)" and a: "\<And>t. t\<in>T \<Longrightarrow> \<exists>i\<in>K. A(i,t)"
    and g: "\<And>i. i\<in>K \<Longrightarrow> G(i)\<in>K->D"
    and b: "\<And>i t. \<lbrakk>i\<in>K; t\<in>T; A(i,t)\<rbrakk> \<Longrightarrow> \<exists>j\<in>K. M(t,G(i)`j)"
  shows "short_list(K,T,D,M)"
proof -
  obtain h where h: "h\<in>surj(K,K\<times>K)" using infinite_pair_list[OF k] by blast
  have p: "\<And>i j. \<lbrakk>i\<in>K; j\<in>K\<rbrakk> \<Longrightarrow> G(i)`j\<in>D" by (rule apply_type, rule g, assumption+)
  obtain f where f: "f\<in>K->D" and e: "\<forall>i\<in>K. \<forall>j\<in>K. \<exists>n\<in>K. f`n=G(i)`j"
    using flatten_rows[where G="\<lambda>i j. G(i)`j", OF h p] by blast
  show ?thesis
  proof (unfold short_list_def, rule bexI[OF _ f], rule ballI)
    fix t assume t: "t\<in>T"
    obtain i where i: "i\<in>K" and v: "A(i,t)" using a[OF t] by blast
    obtain j where j: "j\<in>K" and m: "M(t,G(i)`j)" using b[OF i t v] by blast
    obtain n where n: "n\<in>K" and x: "f`n=G(i)`j" using bspec[OF bspec[OF e i] j] by blast
    show "\<exists>n\<in>K. M(t,f`n)" by (rule bexI[OF _ n], simp only: x, rule m)
  qed
qed

lemma collect_choices:
  assumes k: "InfCard(K)" and c: "choose_in(K,K->D)"
    and a: "\<And>t. t\<in>T \<Longrightarrow> \<exists>i\<in>K. A(i,t)"
    and b: "\<And>i. i\<in>K \<Longrightarrow> short_list(K,{t\<in>T. A(i,t)},D,M)"
  shows "short_list(K,T,D,M)"
proof -
  let ?R = "\<lambda>i f. \<forall>t\<in>{t\<in>T. A(i,t)}. \<exists>j\<in>K. M(t,f`j)"
  obtain g where g: "g\<in>K->(K->D)" and v: "\<forall>i\<in>K. ?R(i,g`i)"
    using choose_rows[where R="?R", OF c b[unfolded short_list_def]] by blast
  show ?thesis
  proof (rule collect_supplied[where A=A and G="\<lambda>i. g`i", OF k a])
    fix i assume i: "i\<in>K"
    show "g`i\<in>K->D" by (rule apply_type[OF g i])
  next
    fix i t assume i: "i\<in>K" and t: "t\<in>T" and h: "A(i,t)"
    show "\<exists>j\<in>K. M(t,g`i`j)" by (rule bspec[OF bspec[OF v i]], rule CollectI, rule t, rule h)
  qed
qed

lemma collect_indexed:
  assumes k: "InfCard(K)" and c: "indexed_choice(K)"
    and a: "\<And>t. t\<in>T \<Longrightarrow> \<exists>i\<in>K. A(i,t)"
    and b: "\<And>i. i\<in>K \<Longrightarrow> short_list(K,{t\<in>T. A(i,t)},D,M)"
  shows "short_list(K,T,D,M)"
  by (rule collect_choices[where A=A, OF k spec[OF c[unfolded indexed_choice_def]] a b])

text \<open>Thinning in a dense presentation can be lifted to the original
  offers if one has choice inside the set of those offers.\<close>

lemma dense_presentation:
  assumes c: "thinning(K,E,L)" and a: "choose_in(K,D)"
    and h: "\<And>e. e\<in>E \<Longrightarrow> \<exists>u\<in>E. L(e,u) \<and> (\<exists>d\<in>D. R(u,d))"
    and t: "\<And>t. t\<in>T \<Longrightarrow> \<exists>e\<in>E. \<forall>u\<in>E. \<forall>d\<in>D. L(e,u) \<and> R(u,d) \<longrightarrow> M(t,d)"
  shows "short_list(K,T,D,M)"
proof -
  let ?F = "{u\<in>E. \<exists>d\<in>D. R(u,d)}"
  have s: "?F\<in>Pow(E)" by blast
  have w: "hits_all(E,?F,L)" unfolding hits_all_def using h by blast
  obtain f where f: "f\<in>K->?F" and g: "\<forall>e\<in>E. \<exists>i\<in>K. L(e,f`i)"
    using mp[OF bspec[OF c[unfolded thinning_def] s] w] unfolding short_list_def by blast
  let ?A = "\<lambda>t u. \<forall>d\<in>D. R(u,d) \<longrightarrow> M(t,d)"
  show ?thesis
  proof (rule lift_list[where L="?A" and R=R, OF a f])
    fix x assume x: "x\<in>T"
    obtain e where e: "e\<in>E" and y: "\<forall>u\<in>E. \<forall>d\<in>D. L(e,u) \<and> R(u,d) \<longrightarrow> M(x,d)" using t[OF x] by blast
    obtain i where i: "i\<in>K" and b: "L(e,f`i)" using bspec[OF g e] by blast
    show "\<exists>i\<in>K. ?A(x,f`i)" by (rule bexI[OF _ i], use y b apply_type[OF f i] in blast)
  next
    fix e assume "e\<in>?F" then show "\<exists>d\<in>D. R(e,d)" by blast
  next
    fix x e d assume "x\<in>T" "e\<in>?F" "d\<in>D" "?A(x,e)" "R(e,d)"
    then show "M(x,d)" by blast
  qed
qed

end
