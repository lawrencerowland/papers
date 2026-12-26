theory Test_Matrices
 imports Mask_Words
begin

context word_field
begin

section \<open>One column for each test\<close>

definition table_of :: "[i,i,i,i,i,i,i]\<Rightarrow>i" where
  "table_of(X,A,B,T,j,p,f) \<equiv> (\<lambda>b\<in>B. \<lambda>t\<in>T. j`maskv(X,A,passed(X,p,t),f)`b)"

lemma table_row:
  "b\<in>B \<Longrightarrow> table_of(X,A,B,T,j,p,f)`b=(\<lambda>t\<in>T. j`maskv(X,A,passed(X,p,t),f)`b)"
  unfolding table_of_def by simp

lemma table_at:
  "\<lbrakk>b\<in>B; t\<in>T\<rbrakk> \<Longrightarrow> table_of(X,A,B,T,j,p,f)`b`t = j`maskv(X,A,passed(X,p,t),f)`b"
  unfolding table_of_def by simp

lemma test_word:
  "\<lbrakk>coordinates(X\<times>A,V,B,j); mask_host(X,A,V); f\<in>X -> A\<rbrakk> \<Longrightarrow> j`maskv(X,A,passed(X,p,t),f)\<in>smallv(B)"
  by (rule cc_val, assumption, rule mask_in, assumption, rule passed_sub, assumption)

theorem all_columns_finite:
  assumes c: "coordinates(X\<times>A,V,B,j)" and h: "mask_host(X,A,V)" and f: "f\<in>X -> A"
  shows "column_finite(B,T,K,z0,table_of(X,A,B,T,j,p,f))"
proof (unfold column_finite_def, rule conjI)
  show "table_of(X,A,B,T,j,p,f)\<in>B -> (T -> K)"
    unfolding table_of_def by (intro lam_type, rule v_at[OF sv_fun[OF test_word[OF c h f]]], assumption)
next
  show "\<forall>t\<in>T. Finite({b\<in>B. table_of(X,A,B,T,j,p,f)`b`t\<noteq>z0})"
  proof
    fix t assume t: "t\<in>T"
    have eq: "{b\<in>B. table_of(X,A,B,T,j,p,f)`b`t\<noteq>z0}=vsupp(B,j`maskv(X,A,passed(X,p,t),f))"
      unfolding vsupp_def by (auto simp add: table_at t)
    show "Finite({b\<in>B. table_of(X,A,B,T,j,p,f)`b`t\<noteq>z0})" by (subst eq, rule sv_fin[OF test_word[OF c h f]])
  qed
qed

lemma column_diff_support:
  assumes c: "coordinates(X\<times>A,V,B,j)" and h: "mask_host(X,A,V)" and f: "f\<in>X -> A" and g: "g\<in>X -> A"
  shows "vsupp(B,j`mask_diff(X,A,passed(X,p,t),f,g))=
    mismatch(B,j`maskv(X,A,passed(X,p,t),f),j`maskv(X,A,passed(X,p,t),g))"
  unfolding mask_diff_def mismatch_def
  by (subst vl_d[OF cc_lin[OF c] mask_in[OF h passed_sub f] mask_in[OF h passed_sub g]],
      rule vs_diff[OF sv_fun[OF test_word[OF c h f]] sv_fun[OF test_word[OF c h g]]])

lemma table_diff_row:
  assumes b: "b\<in>B" and t: "t\<in>T"
    and n: "j`maskv(X,A,passed(X,p,t),f)`b\<noteq>j`maskv(X,A,passed(X,p,t),g)`b"
  shows "table_of(X,A,B,T,j,p,f)`b\<noteq>table_of(X,A,B,T,j,p,g)`b"
proof
  assume e: "table_of(X,A,B,T,j,p,f)`b=table_of(X,A,B,T,j,p,g)`b"
  have "table_of(X,A,B,T,j,p,f)`b`t=table_of(X,A,B,T,j,p,g)`b`t" by (simp only: e)
  thus False using n by (simp only: table_at[OF b t])
qed

lemma table_cut:
  assumes b: "b\<in>B" and n: "table_of(X,A,B,T,j,p,f)`b\<noteq>table_of(X,A,B,T,j,p,g)`b"
  shows "\<exists>t\<in>T. j`maskv(X,A,passed(X,p,t),f)`b\<noteq>j`maskv(X,A,passed(X,p,t),g)`b"
proof (rule ccontr)
  assume no: "\<not>(\<exists>t\<in>T. j`maskv(X,A,passed(X,p,t),f)`b\<noteq>j`maskv(X,A,passed(X,p,t),g)`b)"
  have e: "\<And>t. t\<in>T \<Longrightarrow> j`maskv(X,A,passed(X,p,t),f)`b=j`maskv(X,A,passed(X,p,t),g)`b"
    using no by blast
  show False by (rule notE[OF n], simp only: table_row[OF b], rule lam_cong, rule refl, rule e, assumption)
qed

theorem changed_rows_exact:
  assumes c: "coordinates(X\<times>A,V,B,j)" and h: "mask_host(X,A,V)" and f: "f\<in>X -> A" and g: "g\<in>X -> A"
  shows "mismatch(B,table_of(X,A,B,T,j,p,f),table_of(X,A,B,T,j,p,g)) =
    (\<Union>t\<in>T. vsupp(B,j`mask_diff(X,A,passed(X,p,t),f,g)))"
proof (simp only: column_diff_support[OF c h f g], unfold mismatch_def, rule equalityI)
  show "{b\<in>B. table_of(X,A,B,T,j,p,f)`b\<noteq>table_of(X,A,B,T,j,p,g)`b} \<subseteq>
     (\<Union>t\<in>T. {b\<in>B. j`maskv(X,A,passed(X,p,t),f)`b\<noteq>j`maskv(X,A,passed(X,p,t),g)`b})"
  proof (rule subsetI, erule CollectE)
    fix b assume b: "b\<in>B" and ne: "table_of(X,A,B,T,j,p,f)`b\<noteq>table_of(X,A,B,T,j,p,g)`b"
    show "b\<in>(\<Union>t\<in>T. {b\<in>B. j`maskv(X,A,passed(X,p,t),f)`b\<noteq>j`maskv(X,A,passed(X,p,t),g)`b})"
      using table_cut[OF b ne] b by blast
  qed
  show "(\<Union>t\<in>T. {b\<in>B. j`maskv(X,A,passed(X,p,t),f)`b\<noteq>j`maskv(X,A,passed(X,p,t),g)`b}) \<subseteq>
      {b\<in>B. table_of(X,A,B,T,j,p,f)`b\<noteq>table_of(X,A,B,T,j,p,g)`b}"
    by (rule subsetI, erule UN_E, erule CollectE, rule CollectI, assumption, rule table_diff_row, assumption+)
qed



text \<open>Only the intersection with the actual edit set can affect a
difference column. There are finitely many such intersections.\<close>

theorem table_finite_change:
  assumes c: "coordinates(X\<times>A,V,B,j)" and h: "mask_host(X,A,V)"
    and f: "f\<in>X -> A" and g: "g\<in>chart(X,A,f)"
  shows "Finite(mismatch(B,table_of(X,A,B,T,j,p,f),table_of(X,A,B,T,j,p,g)))"
proof -
  let ?E="mismatch(X,f,g)"
  let ?L="\<lambda>U. vsupp(B,j`mask_diff(X,A,U,f,g))"
  note y=chart_word[OF g]
  have fin: "Finite(?E)" using g unfolding chart_def by blast
  have sub: "(\<Union>t\<in>T. ?L(passed(X,p,t)))\<subseteq>(\<Union>U\<in>Pow(?E). ?L(U))"
  proof (rule subsetI, erule UN_E)
    fix b t assume "t\<in>T" and a: "b\<in>?L(passed(X,p,t))"
    have u: "passed(X,p,t)\<inter>?E\<in>Pow(?E)" by blast
    show "b\<in>(\<Union>U\<in>Pow(?E). ?L(U))"
      by (rule UN_I[OF u], subst mask_cut[symmetric], rule a)
  qed
  show ?thesis
  proof (subst changed_rows_exact[OF c h f y], rule subset_Finite[OF sub], rule finite_many_parts[OF Finite_Pow[OF fin]])
    fix U assume u: "U\<in>Pow(?E)"
    have s: "U\<subseteq>X" using u unfolding mismatch_def by blast
    show "Finite(?L(U))" by (rule sv_fin[OF cc_val[OF c mask_diff_in[OF cc_sb[OF c] h s f y]]])
  qed
qed

definition read_back :: "[i,i,i,i,i,i]\<Rightarrow>i" where
  "read_back(X,A,j,f,x,v) \<equiv> (if x\<in>X then converse(j)`v`\<langle>x,f`x\<rangle> else z0)"

lemma read_back_linear:
  assumes c: "coordinates(X\<times>A,V,B,j)" and f: "f\<in>X -> A"
  shows "local_reader(B,read_back(X,A,j,f))"
proof (unfold local_reader_def, intro allI conjI ballI)
  fix x
  show "read_back(X,A,j,f,x,nullv(B))=z0"
    unfolding read_back_def by (cases "x\<in>X", simp_all add: cc_back_zero[OF c] apply_type[OF f])
next
  fix x v w a assume v: "v\<in>smallv(B)" and w: "w\<in>smallv(B)" and a: "a\<in>K"
  show "read_back(X,A,j,f,x,vdiff(B,v,vscale(B,a,w))) =
     read_back(X,A,j,f,x,v)-\<^sub>ka*\<^sub>kread_back(X,A,j,f,x,w)"
    unfolding read_back_def by (cases "x\<in>X", simp_all add: cc_back_d[OF c v sv_m[OF a w]] cc_back_m[OF c a w] a apply_type[OF f])
qed

theorem isolates_edited_coordinates:
  assumes c: "coordinates(X\<times>A,V,B,j)" and h: "mask_host(X,A,V)"
    and p: "p\<in>inj(X,Pow(I))" and f: "f\<in>X -> A" and g: "g\<in>chart(X,A,f)"
  shows "singles(B,mismatch(B,table_of(X,A,B,tests(I),j,p,f),table_of(X,A,B,tests(I),j,p,g)),
    mismatch(X,f,g),read_back(X,A,j,f))"
proof -
  let ?D="mismatch(X,f,g)"
  let ?M="\<lambda>u. table_of(X,A,B,tests(I),j,p,u)"
  let ?S="mismatch(B,?M(f),?M(g))"
  note y=chart_word[OF g]
  have fin: "Finite(?D)" using g unfolding chart_def by blast
  have d: "?D\<subseteq>X" unfolding mismatch_def by blast
  show ?thesis
  proof (unfold singles_def, rule ballI)
    fix x assume x: "x\<in>?D"
    obtain t where t: "t\<in>tests(I)" and e: "passed(X,p,t)\<inter>?D={x}"
      using single_test[OF p fin d x] by blast
    let ?u="mask_diff(X,A,passed(X,p,t),f,g)"
    note u=mask_diff_in[OF cc_sb[OF c] h passed_sub f y, of p t]
    have on: "vsupp(B,j`?u)\<subseteq>?S" by (subst changed_rows_exact[OF c h f y], rule UN_upper[OF t])
    have id: "\<forall>l\<in>?D. read_back(X,A,j,f,l,j`?u)=(if l=x then u1 else z0)"
    proof
      fix l assume l: "l\<in>?D"
      show "read_back(X,A,j,f,l,j`?u)=(if l=x then u1 else z0)"
        unfolding read_back_def by (simp only: if_P[OF subsetD[OF d l]] cc_rec[OF c u] mask_separates[OF l f e])
    qed
    show "\<exists>v\<in>smallv(B). vsupp(B,v)\<subseteq>?S \<and> (\<forall>l\<in>?D. read_back(X,A,j,f,l,v)=(if l=x then u1 else z0))"
      by (rule bexI[OF _ cc_val[OF c u]], rule conjI[OF on id])
  qed
qed


theorem edits_le_rows:
  assumes c: "coordinates(X\<times>A,V,B,j)" and h: "mask_host(X,A,V)"
    and p: "p\<in>inj(X,Pow(I))" and f: "f\<in>X -> A" and g: "g\<in>chart(X,A,f)"
  shows "mismatch(X,f,g) \<lesssim> mismatch(B,table_of(X,A,B,tests(I),j,p,f),table_of(X,A,B,tests(I),j,p,g))"
proof -
  let ?M="\<lambda>u. table_of(X,A,B,tests(I),j,p,u)"
  have small: "mismatch(B,?M(f),?M(g))\<in>Fin(B)"
    by (rule Finite_Fin[OF table_finite_change[OF c h f g]], unfold mismatch_def, blast)
  show ?thesis by (rule independent_readings[OF small read_back_linear[OF c f] isolates_edited_coordinates[OF c h p f g]])
qed

theorem power_file_selector:
  assumes ord: "ordered_selection" and w: "wo_set(I)" and p: "p\<in>inj(X,Pow(I))" and a: "a\<in>A"
    and h: "mask_host(X,A,V)" and v: "free_on(X\<times>A,V)"
  shows "\<exists>s. word_selector(X,A,s)"
proof -
  obtain B j where c: "coordinates(X\<times>A,V,B,j)" using v unfolding free_on_def by blast
  show ?thesis
    by (rule row_transfer[where M="\<lambda>u. table_of(X,A,B,tests(I),j,p,u)" and R=K and z=z0 and B=B,
        OF ord wo_tests[OF w] a],
        rule all_columns_finite[OF c h], assumption, rule table_finite_change[OF c h], assumption+,
        rule edits_le_rows[OF c h p], assumption+)
qed

text \<open>A space of functions containing all the masked indicators is
enough for this step. Completeness will only be used to get coordinates.\<close>

theorem power_from_masks:
  assumes ord: "ordered_selection" and hosts: "\<And>X A. \<exists>V. mask_host(X,A,V) \<and> free_on(X\<times>A,V)"
  shows "power_selection"
proof (unfold power_selection_def, intro allI impI)
  fix X A assume b: "\<exists>I. wo_set(I) \<and> X \<lesssim> Pow(I)" and n: "A\<noteq>0"
  obtain I p where w: "wo_set(I)" and p: "p\<in>inj(X,Pow(I))" using b unfolding lepoll_def by blast
  obtain a where a: "a\<in>A" using n by blast
  obtain V where h: "mask_host(X,A,V)" and v: "free_on(X\<times>A,V)" using hosts[of X A] by blast
  show "\<exists>s. word_selector(X,A,s)" by (rule power_file_selector[OF ord w p a h v])
qed

end

end
