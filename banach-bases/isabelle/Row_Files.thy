theory Row_Files
 imports Minimum_Words Enumeration
begin


section \<open>An unbounded row can still be one letter\<close>

definition column_finite :: "[i,i,i,i,i]\<Rightarrow>o" where
  "column_finite(B,T,R,z,M) \<equiv> M\<in>B -> (T -> R) \<and> (\<forall>t\<in>T. Finite({b\<in>B. M`b`t\<noteq>z}))"

definition locations :: "[i,i,i]\<Rightarrow>i" where
  "locations(T,z,v) \<equiv> {t\<in>T. v`t\<noteq>z}"

definition placed :: "[i,i,i,i,i,i]\<Rightarrow>i" where
  "placed(B,T,r,z,M,t) \<equiv> {b\<in>B. M`b`t\<noteq>z \<and> t=earliest(r,locations(T,z,M`b))}"

definition row_files :: "[i,i,i,i,i]\<Rightarrow>i" where
  "row_files(B,T,r,z,M) \<equiv> (\<lambda>t\<in>T. {\<langle>b,M`b\<rangle>. b\<in>placed(B,T,r,z,M,t)})"

definition file_type :: "[i,i,i]\<Rightarrow>i" where
  "file_type(B,T,R) \<equiv> Fin(B \<times> (T -> R))"

lemma file_type_inhabited: "0\<in>file_type(B,T,R)"
  unfolding file_type_def by (rule Fin.emptyI)

lemma placed_finite:
  assumes cf: "column_finite(B,T,R,z,M)" and t: "t\<in>T"
  shows "Finite(placed(B,T,r,z,M,t))"
proof -
  have f: "Finite({b\<in>B. M`b`t\<noteq>z})" using cf t unfolding column_finite_def by blast
  show ?thesis unfolding placed_def by (rule subset_Finite[OF _ f], blast)
qed

lemma row_files_type:
  assumes cf: "column_finite(B,T,R,z,M)"
  shows "row_files(B,T,r,z,M)\<in>T -> file_type(B,T,R)"
proof -
  have m: "M\<in>B -> (T -> R)" using cf unfolding column_finite_def by blast
  show ?thesis unfolding row_files_def file_type_def
  proof (rule lam_type, rule Finite_Fin)
    fix t assume t: "t\<in>T"
    show "Finite({\<langle>b,M`b\<rangle>. b\<in>placed(B,T,r,z,M,t)})"
      by (rule Finite_RepFun, rule placed_finite[OF cf t])
  next
    fix t assume t: "t\<in>T"
    show "{\<langle>b,M`b\<rangle>. b\<in>placed(B,T,r,z,M,t)} \<subseteq> B \<times> (T -> R)"
      unfolding placed_def by (rule subsetI, erule RepFunE, hypsubst, rule SigmaI, blast, rule apply_type[OF m], blast)
  qed
qed

lemma filed_iff:
  assumes t: "t\<in>T"
  shows "\<langle>b,v\<rangle>\<in>row_files(B,T,r,z,M)`t \<longleftrightarrow>
         b\<in>B \<and> M`b`t\<noteq>z \<and> t=earliest(r,locations(T,z,M`b)) \<and> v=M`b"
  unfolding row_files_def placed_def by (simp only: beta[OF t], blast)

lemma row_has_file:
  assumes wo: "well_ord(T,r)" and b: "b\<in>B" and n: "\<exists>t\<in>T. M`b`t\<noteq>z"
  shows "\<exists>t\<in>T. \<langle>b,M`b\<rangle>\<in>row_files(B,T,r,z,M)`t"
proof -
  let ?t="earliest(r,locations(T,z,M`b))"
  have a: "?t\<in>locations(T,z,M`b)"
    by (rule earliest_in[OF wo], unfold locations_def, blast, use n in blast)
  have t: "?t\<in>T" and d: "M`b`?t\<noteq>z" using a unfolding locations_def by blast+
  show ?thesis by (rule bexI[OF _ t], rule iffD2[OF filed_iff[OF t]], use b d in blast)
qed

lemma files_at_same:
  assumes b: "b\<in>placed(B,T,r,z,M,t)" and same: "M`b=N`b"
  shows "b\<in>placed(B,T,r,z,N,t)"
  using b same unfolding placed_def by auto

lemma not_bad_slot:
  assumes b: "b\<in>placed(B,T,r,z,M,t)"
    and nt: "t\<notin>{earliest(r,locations(T,z,M`b)). b\<in>D}"
  shows "b\<in>B \<and> b\<notin>D"
proof -
  have x: "b\<in>B" and q: "t=earliest(r,locations(T,z,M`b))" using b unfolding placed_def by blast+
  show ?thesis by (rule conjI[OF x], rule notI, rule notE[OF nt], subst q, rule RepFunI, assumption)
qed

lemma files_diff_sub:
  assumes t: "t\<in>T" and ne: "row_files(B,T,r,z,M)`t\<noteq>row_files(B,T,r,z,N)`t"
  shows "t\<in>{earliest(r,locations(T,z,M`b)). b\<in>mismatch(B,M,N)}
         \<union> {earliest(r,locations(T,z,N`b)). b\<in>mismatch(B,M,N)}"
proof (rule ccontr)
  assume none: "t\<notin>{earliest(r,locations(T,z,M`b)). b\<in>mismatch(B,M,N)}
         \<union> {earliest(r,locations(T,z,N`b)). b\<in>mismatch(B,M,N)}"
  have m: "\<And>b. b\<in>placed(B,T,r,z,M,t) \<Longrightarrow> M`b=N`b"
  proof -
    fix b assume a: "b\<in>placed(B,T,r,z,M,t)"
    have h: "t\<notin>{earliest(r,locations(T,z,M`b)). b\<in>mismatch(B,M,N)}" by (rule notI, rule notE[OF none], rule UnI1, assumption)
    show "M`b=N`b" using not_bad_slot[OF a h] unfolding mismatch_def by blast
  qed
  have n: "\<And>b. b\<in>placed(B,T,r,z,N,t) \<Longrightarrow> N`b=M`b"
  proof -
    fix b assume a: "b\<in>placed(B,T,r,z,N,t)"
    have h: "t\<notin>{earliest(r,locations(T,z,N`b)). b\<in>mismatch(B,M,N)}" by (rule notI, rule notE[OF none], rule UnI2, assumption)
    show "N`b=M`b" by (rule sym, use not_bad_slot[OF a h, unfolded mismatch_def] in blast)
  qed
  show False
  proof (rule notE[OF ne], unfold row_files_def, simp only: beta[OF t], rule equalityI)
    show "{\<langle>b,M`b\<rangle>. b\<in>placed(B,T,r,z,M,t)} \<subseteq> {\<langle>b,N`b\<rangle>. b\<in>placed(B,T,r,z,N,t)}"
      by (rule subsetI, erule RepFunE, hypsubst, frule m, subst m, assumption,
          rule RepFunI, rule files_at_same, assumption+)
    show "{\<langle>b,N`b\<rangle>. b\<in>placed(B,T,r,z,N,t)} \<subseteq> {\<langle>b,M`b\<rangle>. b\<in>placed(B,T,r,z,M,t)}"
      by (rule subsetI, erule RepFunE, hypsubst, frule n, subst n, assumption,
          rule RepFunI, rule files_at_same, assumption+)
  qed
qed

lemma files_stable:
  assumes f: "Finite(mismatch(B,M,N))"
  shows "Finite(mismatch(T,row_files(B,T,r,z,M),row_files(B,T,r,z,N)))"
proof -
  have s: "mismatch(T,row_files(B,T,r,z,M),row_files(B,T,r,z,N)) \<subseteq>
      {earliest(r,locations(T,z,M`b)). b\<in>mismatch(B,M,N)} \<union>
      {earliest(r,locations(T,z,N`b)). b\<in>mismatch(B,M,N)}"
    by (rule subsetI, unfold mismatch_def, erule CollectE, rule files_diff_sub[unfolded mismatch_def], assumption+)
  show ?thesis by (rule subset_Finite[OF s], rule Finite_Un, rule Finite_RepFun[OF f], rule Finite_RepFun[OF f])
qed

section \<open>Charge every row name mentioned in an altered file\<close>

definition cost_set :: "[i,i,i]\<Rightarrow>i" where
  "cost_set(T,p,q) \<equiv> (\<Union>t\<in>mismatch(T,p,q). domain(p`t)\<union>domain(q`t))"

lemma finite_dom:
  assumes f: "Finite(F)"
  shows "Finite(domain(F))"
  by (rule subset_Finite[OF _ Finite_RepFun[OF f, where f=fst]], rule subsetI, erule domainE,
       drule RepFunI[where f=fst], simp)

lemma cost_old:
  assumes t: "t\<in>T" and ne: "p`t\<noteq>q`t" and old: "\<langle>b,v\<rangle>\<in>p`t"
  shows "b\<in>cost_set(T,p,q)"
proof -
  have j: "t\<in>mismatch(T,p,q)" using t ne unfolding mismatch_def by simp
  show ?thesis unfolding cost_set_def by (rule UN_I[OF j], rule UnI1, use old in blast)
qed

lemma cost_new:
  assumes t: "t\<in>T" and ne: "p`t\<noteq>q`t" and new: "\<langle>b,v\<rangle>\<in>q`t"
  shows "b\<in>cost_set(T,p,q)"
proof -
  have j: "t\<in>mismatch(T,p,q)" using t ne unfolding mismatch_def by simp
  show ?thesis unfolding cost_set_def by (rule UN_I[OF j], rule UnI2, use new in blast)
qed

lemma cost_finite:
  assumes a: "p\<in>T -> file_type(B,T,R)" and b: "q\<in>chart(T,file_type(B,T,R),p)"
  shows "Finite(cost_set(T,p,q))"
proof -
  have f: "Finite(mismatch(T,p,q))" using b unfolding chart_def by blast
  have q: "q\<in>T -> file_type(B,T,R)" by (rule chart_word[OF b])
  show ?thesis unfolding cost_set_def
  proof (rule finite_many_parts[OF f])
    fix t assume t: "t\<in>mismatch(T,p,q)"
    have j: "t\<in>T" using t unfolding mismatch_def by blast
    note u=apply_type[OF a j] and v=apply_type[OF q j]
    show "Finite(domain(p`t)\<union>domain(q`t))"
      by (rule Finite_Un, rule finite_dom[OF Fin_into_Finite[OF u[unfolded file_type_def]]],
          rule finite_dom[OF Fin_into_Finite[OF v[unfolded file_type_def]]])
  qed
qed

lemma file_different:
  assumes t: "t\<in>T" and old: "\<langle>b,v\<rangle>\<in>p`t" and ne: "\<langle>b,v\<rangle>\<notin>q`t"
  shows "b\<in>cost_set(T,p,u) \<union> cost_set(T,q,u)"
proof (cases "p`t=u`t")
  case True
  have here: "\<langle>b,v\<rangle>\<in>u`t" using old True by simp
  have diff: "q`t\<noteq>u`t" using ne here by auto
  show ?thesis by (rule UnI2, rule cost_new[OF t diff here])
next
  case False
  show ?thesis by (rule UnI1, rule cost_old[OF t False old])
qed

lemma changed_nonzero:
  assumes w: "well_ord(T,r)" and b: "b\<in>B" and ne: "M`b\<noteq>N`b" and n: "\<exists>t\<in>T. M`b`t\<noteq>z"
  shows "b\<in>cost_set(T,row_files(B,T,r,z,M),u) \<union> cost_set(T,row_files(B,T,r,z,N),u)"
proof -
  obtain t where t: "t\<in>T" and e: "\<langle>b,M`b\<rangle>\<in>row_files(B,T,r,z,M)`t" using row_has_file[OF w b n] by blast
  have k: "\<langle>b,M`b\<rangle>\<notin>row_files(B,T,r,z,N)`t" using ne filed_iff[OF t, of b "M`b" B r z N] by blast
  show ?thesis by (rule file_different[OF t e k])
qed

theorem charged_rows:
  assumes w: "well_ord(T,r)" and a: "column_finite(B,T,R,z,M)" and d: "column_finite(B,T,R,z,N)"
  shows "mismatch(B,M,N)\<subseteq>cost_set(T,row_files(B,T,r,z,M),u) \<union> cost_set(T,row_files(B,T,r,z,N),u)"
proof (rule subsetI)
  fix b assume j: "b\<in>mismatch(B,M,N)"
  have b: "b\<in>B" and ne: "M`b\<noteq>N`b" using j unfolding mismatch_def by blast+
  let ?x="cost_set(T,row_files(B,T,r,z,M),u)"
  let ?y="cost_set(T,row_files(B,T,r,z,N),u)"
  show "b\<in>?x\<union>?y"
  proof (cases "\<exists>t\<in>T. M`b`t\<noteq>z")
    case True
    show ?thesis by (rule changed_nonzero[OF w b ne True])
  next
    case False
    have m: "M`b\<in>T -> R" and n: "N`b\<in>T -> R"
      by (rule apply_type[OF conjunct1[OF a[unfolded column_finite_def]] b],
          rule apply_type[OF conjunct1[OF d[unfolded column_finite_def]] b])
    have h: "\<exists>t\<in>T. N`b`t\<noteq>z"
    proof (rule ccontr)
      assume no: "\<not>(\<exists>t\<in>T. N`b`t\<noteq>z)"
      show False
      proof (rule notE[OF ne], rule fun_extension[OF m n])
        fix t assume t: "t\<in>T"
        have p: "M`b`t=z" using False t by blast
        have q: "N`b`t=z" using no t by blast
        show "M`b`t=N`b`t" by (simp only: p q)
      qed
    qed
    have s: "N`b\<noteq>M`b" using ne by auto
    show ?thesis by (subst Un_commute, rule changed_nonzero[OF w b s h])
  qed
qed

end
