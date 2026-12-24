section \<open>Keeping a list of offers\<close>
theory Covers imports Indexed_Choice
begin

text \<open>T is a collection of tests, D a collection of offers and M
  their compatibility relation. A cover uses every test. Restrictions
  to intervals will simply change T.\<close>

definition hits_all :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "hits_all(T,D,M) \<equiv> \<forall>t\<in>T. \<exists>d\<in>D. M(t,d)"

definition short_list :: "[i,i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "short_list(K,T,D,M) \<equiv> \<exists>f\<in>K->D. \<forall>t\<in>T. \<exists>i\<in>K. M(t,f`i)"

definition thinning :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "thinning(K,P,M) \<equiv> \<forall>D\<in>Pow(P). hits_all(P,D,M) \<longrightarrow> short_list(K,P,D,M)"

lemma lift_list:
  assumes c: "choose_in(K,D)" and f: "f\<in>K->E"
    and b: "\<And>t. t\<in>T \<Longrightarrow> \<exists>i\<in>K. L(t,f`i)"
    and h: "\<And>e. e\<in>E \<Longrightarrow> \<exists>d\<in>D. R(e,d)"
    and a: "\<And>t e d. \<lbrakk>t\<in>T; e\<in>E; d\<in>D; L(t,e); R(e,d)\<rbrakk> \<Longrightarrow> M(t,d)"
  shows "short_list(K,T,D,M)"
proof -
  have r: "\<And>i. i\<in>K \<Longrightarrow> \<exists>d\<in>D. R(f`i,d)" by (rule h, rule apply_type[OF f], assumption)
  obtain g where g: "g\<in>K->D" and p: "\<forall>i\<in>K. R(f`i,g`i)"
    using choose_rows[where R="\<lambda>i d. R(f`i,d)", OF c r] by blast
  show ?thesis
  proof (unfold short_list_def, rule bexI[OF _ g], rule ballI)
    fix t assume t: "t\<in>T"
    obtain i where i: "i\<in>K" and v: "L(t,f`i)" using b[OF t] by blast
    show "\<exists>i\<in>K. M(t,g`i)" by (rule bexI[OF _ i], rule a[OF t apply_type[OF f i] apply_type[OF g i] v bspec[OF p i]])
  qed
qed

end
