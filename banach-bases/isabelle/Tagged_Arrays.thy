theory Tagged_Arrays
 imports Enumeration
begin

section \<open>Pairs of subsets and disjoint blocks\<close>

definition separate_blocks :: "[i,i]\<Rightarrow>o" where
  "separate_blocks(X,L) \<equiv> (\<forall>C\<in>L. C\<subseteq>X \<and> C\<noteq>0 \<and> (\<forall>D\<in>L. C\<inter>D\<noteq>0 \<longrightarrow> C=D))"

definition block_choice :: "i\<Rightarrow>o" where
  "block_choice(X) \<equiv> \<forall>L. separate_blocks(X,L) \<longrightarrow> (\<exists>f. f\<in>(\<Prod>C\<in>L. C))"

definition entry :: "[i,i]\<Rightarrow>i" where "entry(T,i) \<equiv> T``{i}"

lemma entry_mem [simp]: "a\<in>entry(T,i) \<longleftrightarrow> \<langle>i,a\<rangle>\<in>T"
  unfolding entry_def by blast

definition rows :: "[i,i,i\<Rightarrow>i]\<Rightarrow>i" where
  "rows(Q,A,h) \<equiv> {p\<in>Q\<times>A. snd(p)\<in>h(fst(p))}"

lemma rows_mem [simp]:
  "\<langle>i,a\<rangle>\<in>rows(Q,A,h) \<longleftrightarrow> i\<in>Q \<and> a\<in>A \<and> a\<in>h(i)"
  unfolding rows_def by auto

lemma rows_sub: "rows(Q,A,h)\<subseteq>Q\<times>A" unfolding rows_def by blast

lemma rows_Pow: "rows(Q,A,h)\<in>Pow(Q\<times>A)"
  by (rule PowI[OF rows_sub])

lemma entry_rows:
  assumes i: "i\<in>Q" and h: "h(i)\<in>Pow(A)"
  shows "entry(rows(Q,A,h),i)=h(i)"
  by (rule equalityI, auto simp: i, use h in blast)

definition tagged :: "[i,i]\<Rightarrow>i" where
  "tagged(U,V) \<equiv> {Inl(a). a\<in>U} \<union> {Inr(b). b\<in>V}"

lemma tagged_type:
  "\<lbrakk>U\<subseteq>A; V\<subseteq>B\<rbrakk> \<Longrightarrow> tagged(U,V)\<in>Pow(A+B)"
  unfolding tagged_def by (auto intro: InlI InrI)

lemma tagged_left [simp]: "Inl(a)\<in>tagged(U,V) \<longleftrightarrow> a\<in>U"
  unfolding tagged_def by auto

lemma tagged_right [simp]: "Inr(b)\<in>tagged(U,V) \<longleftrightarrow> b\<in>V"
  unfolding tagged_def by auto

lemma tagged_eq: "tagged(U,V)=tagged(X,Y) \<Longrightarrow> U=X \<and> V=Y"
proof -
  assume e: "tagged(U,V)=tagged(X,Y)"
  have "\<And>a. a\<in>U \<longleftrightarrow> a\<in>X" by (subst tagged_left[symmetric, where V=V], subst e, rule tagged_left)
  moreover have "\<And>a. a\<in>V \<longleftrightarrow> a\<in>Y" by (subst tagged_right[symmetric, where U=U], subst e, rule tagged_right)
  ultimately show ?thesis by (blast 5)
qed

definition read_right :: "[i,i]\<Rightarrow>i" where
  "read_right(A,t) \<equiv> {a\<in>A. Inr(a)\<in>t}"

lemma read_right_tag:
  "V\<in>Pow(A) \<Longrightarrow> read_right(A,tagged(U,V))=V"
  unfolding read_right_def by auto

definition coded_block :: "[i,i]\<Rightarrow>i" where
  "coded_block(t,Y) \<equiv> {tagged(t,y). y\<in>Y}"

lemma coded_block_type:
  assumes t: "t\<in>Pow(B)" and y: "Y\<subseteq>Pow(A)"
  shows "coded_block(t,Y)\<subseteq>Pow(B+A)"
  unfolding coded_block_def by (rule subsetI, erule RepFunE, hypsubst, rule tagged_type[OF PowD[OF t]], rule PowD, rule subsetD[OF y], assumption)

lemma coded_block_disjoint:
  "coded_block(t,Y)\<inter>coded_block(u,Z)\<noteq>0 \<Longrightarrow> t=u"
  unfolding coded_block_def by (blast dest: tagged_eq)

lemma coded_block_read:
  assumes t: "y\<in>coded_block(t,Y)" and a: "Y\<subseteq>Pow(A)"
  shows "read_right(A,y)\<in>Y"
proof -
  obtain x where x: "x\<in>Y" and e: "y=tagged(t,x)" using t unfolding coded_block_def by blast
  show ?thesis by (simp only: e read_right_tag[OF subsetD[OF a x]] x)
qed

lemma simultaneous_choice:
  fixes t F :: "i\<Rightarrow>i"
  assumes c: "block_choice(Pow(B+A))"
    and t: "\<And>s. s\<in>D \<Longrightarrow> t(s)\<in>Pow(B)"
    and i: "\<And>s v. \<lbrakk>s\<in>D; v\<in>D; t(s)=t(v)\<rbrakk> \<Longrightarrow> s=v"
    and a: "\<And>s. s\<in>D \<Longrightarrow> F(s)\<subseteq>Pow(A)"
    and u: "\<And>s. s\<in>D \<Longrightarrow> F(s)\<noteq>0"
  shows "\<exists>f. f\<in>(\<Prod>s\<in>D. F(s))"
proof -
  let ?b = "\<lambda>s. coded_block(t(s),F(s))"
  let ?L = "{?b(s). s\<in>D}"
  have l: "separate_blocks(Pow(B+A),?L)"
  proof (unfold separate_blocks_def, rule ballI, erule RepFunE, hypsubst)
    fix s assume s: "s\<in>D"
    have b: "?b(s)\<noteq>0" using u[OF s] unfolding coded_block_def by blast
    show "?b(s)\<subseteq>Pow(B+A) \<and> ?b(s)\<noteq>0 \<and> (\<forall>C\<in>?L. ?b(s)\<inter>C\<noteq>0 \<longrightarrow> ?b(s)=C)"
    proof (rule conjI[OF coded_block_type[OF t[OF s] a[OF s]] conjI[OF b]], rule ballI, erule RepFunE, hypsubst, rule impI)
      fix v assume v: "v\<in>D" and d: "?b(s)\<inter>?b(v)\<noteq>0"
      have h: "s=v" by (rule i[OF s v coded_block_disjoint[OF d]])
      show "?b(s)=?b(v)" by (simp only: h)
    qed
  qed
  obtain g where g: "g\<in>(\<Prod>C\<in>?L. C)" using c l unfolding block_choice_def by (blast 5)
  show ?thesis
  proof (rule exI[where x="\<lambda>s\<in>D. read_right(A,g`?b(s))"], rule lam_type)
    fix s assume s: "s\<in>D"
    have x: "?b(s)\<in>?L" by (rule RepFunI[OF s])
    show "read_right(A,g`?b(s))\<in>F(s)" by (rule coded_block_read[OF apply_type[OF g x] a[OF s]])
  qed
qed

section \<open>Coding partial arrays of subsets without losing empty rows\<close>

definition array_code :: "[i,i]\<Rightarrow>i" where
  "array_code(A,s) \<equiv> tagged(domain(s),rows(domain(s),A,\<lambda>i. s`i))"

lemma array_code_type:
  assumes d: "domain(s)\<subseteq>K"
  shows "array_code(A,s)\<in>Pow(K+(K\<times>A))"
  unfolding array_code_def by (rule tagged_type[OF d], rule subset_trans[OF rows_sub], use d in blast)

lemma array_code_unique:
  assumes s: "s\<in>i -> Pow(A)" and t: "t\<in>j -> Pow(A)" and e: "array_code(A,s)=array_code(A,t)"
  shows "s=t"
proof -
  note h=tagged_eq[OF e[unfolded array_code_def]]
  have u: "i=j" using conjunct1[OF h] by (simp only: domain_of_fun[OF s] domain_of_fun[OF t])
  have y: "t\<in>i -> Pow(A)" by (simp only: u t)
  have v: "rows(i,A,\<lambda>k. s`k)=rows(i,A,\<lambda>k. t`k)" using conjunct2[OF h]
    by (simp only: domain_of_fun[OF s] domain_of_fun[OF y])
  show "s=t"
  proof (rule fun_extension[OF s y])
    fix k assume k: "k\<in>i"
    show "s`k=t`k" by (rule trans[OF sym[OF entry_rows[where h="\<lambda>i. s`i", OF k apply_type[OF s k]]]], subst v, rule entry_rows[where h="\<lambda>i. t`i", OF k apply_type[OF y k]])
  qed
qed

theorem power_from_blocks:
  assumes c: "\<And>B. wo_set(B) \<Longrightarrow> block_choice(Pow(B))" and w: "wo_set(A)"
  shows "wo_set(Pow(A))"
proof -
  let ?Y="Pow(A)"
  let ?K="jump_cardinal(?Y)"
  let ?D="{s\<in>(\<Union>i\<in>?K. i -> ?Y). ?Y-range(s)\<noteq>0}"
  let ?B="?K+(?K\<times>A)"
  have k: "wo_set(?K)" by (rule wo_ord[OF Ord_jump_cardinal])
  have b: "block_choice(Pow(?B+A))" by (rule c[OF wo_sum[OF wo_sum[OF k wo_pair[OF k w]] w]])
  have t: "\<And>s. s\<in>?D \<Longrightarrow> array_code(A,s)\<in>Pow(?B)"
  proof -
    fix s assume s: "s\<in>?D"
    obtain i where i: "i\<in>?K" and f: "s\<in>i -> ?Y" using s by blast
    show "array_code(A,s)\<in>Pow(?B)" by (rule array_code_type, subst domain_of_fun[OF f], rule OrdmemD[OF i Ord_jump_cardinal])
  qed
  have h: "\<And>s v. \<lbrakk>s\<in>?D; v\<in>?D; array_code(A,s)=array_code(A,v)\<rbrakk> \<Longrightarrow> s=v"
  proof -
    fix s v assume s: "s\<in>?D" and v: "v\<in>?D" and e: "array_code(A,s)=array_code(A,v)"
    obtain i where f: "s\<in>i -> ?Y" using s by blast
    obtain j where g: "v\<in>j -> ?Y" using v by blast
    show "s=v" by (rule array_code_unique[OF f g e])
  qed
  have u: "\<And>s. s\<in>?D \<Longrightarrow> ?Y-range(s)\<noteq>0" by (erule CollectD2)
  have d: "\<And>s. s\<in>?D \<Longrightarrow> ?Y-range(s)\<subseteq>?Y" by blast
  obtain f where f: "f\<in>(\<Prod>s\<in>?D. ?Y-range(s))"
    using simultaneous_choice[where t="\<lambda>s. array_code(A,s)" and F="\<lambda>s. ?Y-range(s)", OF b t h d u] by blast
  show ?thesis
  proof (rule wellorder_by_next[where H="\<lambda>i s. f`s"])
    fix i s assume i: "i\<in>?K" and s: "s\<in>inj(i,?Y)" and n: "?Y-range(s)\<noteq>0"
    have v: "s\<in>?D" by (rule CollectI, rule UN_I[OF i], rule inj_is_fun[OF s], rule n)
    show "f`s\<in>?Y-range(s)" by (rule apply_type[OF f v])
  qed
qed

end
