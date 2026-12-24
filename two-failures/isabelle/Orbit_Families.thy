section \<open>Only two levels of well-ordered data are needed\<close>
theory Orbit_Families imports Counting_Changes
begin

text \<open>The outside list is in the model. It need not come equipped
  with a sequence of inside lists. The inner witnesses are requested
  individually, including when the outer ordinal is arbitrarily long.\<close>

definition offered_list :: "[i,i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "offered_list(P,D,A,M) \<equiv> \<exists>J. Ord(J) \<and> (\<exists>g\<in>J->D.
      \<forall>t\<in>P. touches(t,A,M) \<longrightarrow> (\<exists>j\<in>J. M(t,g`j)))"

definition orbit_lists :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "orbit_lists(P,D,M) \<equiv> \<exists>I. Ord(I) \<and> (\<exists>f\<in>I->Pow(P).
     (\<forall>t\<in>P. touches(t,D,M) \<longrightarrow> (\<exists>i\<in>I. touches(t,f`i,M))) \<and>
     (\<forall>i\<in>I. offered_list(P,D,f`i,M)))"

lemma constant_answers:
  assumes b: "InfCard(K)" and g: "x\<in>D" and a: "\<And>t. t\<in>T \<Longrightarrow> M(t,x)"
  shows "short_list(K,T,D,M)"
proof -
  have n: "nat \<le> K" using b unfolding InfCard_def by blast
  have v: "0\<in>K" by (rule subsetD[OF le_imp_subset[OF n] nat_0I])
  have f: "(\<lambda>i\<in>K. x)\<in>K->D" by (rule lam_type, rule g)
  show ?thesis
  proof (unfold short_list_def, rule bexI[OF _ f], rule ballI)
    fix t assume t: "t\<in>T"
    show "\<exists>j\<in>K. M(t,(\<lambda>i\<in>K. x)`j)" by (rule bexI[OF _ v], simp only: beta[OF v], rule a[OF t])
  qed
qed

lemma inner_answers:
  assumes k: "InfCard(K)" and c: "indexed_choice(K)" and z: "indexed_choice(csucc(K))"
    and d: "d\<in>D" and s: "D\<subseteq>P"
    and b: "\<And>x y. \<lbrakk>x\<in>P; y\<in>P; M(x,y)\<rbrakk> \<Longrightarrow> M(y,x)"
    and r: "joint_refinement(P,M)" and l: "no_long_antichain(csucc(K),P,M)"
    and h: "offered_list(P,D,A,M)" and t: "T\<subseteq>P" and a: "\<And>x. x\<in>T \<Longrightarrow> touches(x,A,M)"
  shows "short_list(K,T,D,M)"
proof -
  obtain J g where j: "Ord(J)" and g: "g\<in>J->D" and f: "\<forall>t\<in>P. touches(t,A,M) \<longrightarrow> (\<exists>j\<in>J. M(t,g`j))"
    using h unfolding offered_list_def by blast
  have w: "\<And>i. i\<in>J \<Longrightarrow> {g`i}\<subseteq>P" by (intro singleton_subsetI, rule subsetD[OF s], erule apply_type[OF g])
  show ?thesis
  proof (rule collect_changes[where A="\<lambda>i. {g`i}", OF k c z d t j w b r l])
    fix x assume x: "x\<in>T"
    show "\<exists>i\<in>J. touches(x,{g`i},M)" using mp[OF bspec[OF f subsetD[OF t x]] a[OF x]] unfolding touches_def by auto
  next
    fix i assume i: "i\<in>J"
    show "short_list(K,{x\<in>T. touches(x,{g`i},M)},D,M)"
      by (rule constant_answers[OF k apply_type[OF g i]], unfold touches_def, auto)
  qed
qed

lemma read_orbit_lists:
  assumes h: "orbit_lists(P,D,M)"
  obtains I f where "Ord(I)" "f\<in>I->Pow(P)"
    "\<forall>t\<in>P. touches(t,D,M) \<longrightarrow> (\<exists>i\<in>I. touches(t,f`i,M))"
    "\<forall>i\<in>I. offered_list(P,D,f`i,M)"
  using h unfolding orbit_lists_def by blast

theorem two_lists_suffice:
  assumes k: "InfCard(K)" and c: "indexed_choice(K)" and z: "indexed_choice(csucc(K))"
    and d: "d\<in>D" and s: "D\<subseteq>P"
    and b: "\<And>x y. \<lbrakk>x\<in>P; y\<in>P; M(x,y)\<rbrakk> \<Longrightarrow> M(y,x)"
    and r: "joint_refinement(P,M)" and l: "no_long_antichain(csucc(K),P,M)"
    and h: "orbit_lists(P,D,M)"
  shows "short_list(K,{t\<in>P. touches(t,D,M)},D,M)"
proof -
  let ?T = "{t\<in>P. touches(t,D,M)}"
  obtain I f where i: "Ord(I)" and f: "f\<in>I->Pow(P)"
    and a: "\<forall>t\<in>P. touches(t,D,M) \<longrightarrow> (\<exists>i\<in>I. touches(t,f`i,M))"
    and g: "\<forall>i\<in>I. offered_list(P,D,f`i,M)" by (rule read_orbit_lists[OF h], blast)
  have w: "\<And>j. j\<in>I \<Longrightarrow> f`j\<subseteq>P" by (intro PowD, erule apply_type[OF f])
  have t: "?T\<subseteq>P" by blast
  show ?thesis
  proof (rule collect_changes[where A="\<lambda>i. f`i", OF k c z d t i w b r l])
    fix x assume x: "x\<in>?T"
    show "\<exists>j\<in>I. touches(x,f`j,M)" using x a by blast
  next
    fix j assume j: "j\<in>I"
    show "short_list(K,{x\<in>?T. touches(x,f`j,M)},D,M)"
      by (rule inner_answers[OF k c z d s b r l bspec[OF g j]], blast+)
  qed
qed

theorem orbit_thinning:
  assumes k: "InfCard(K)" and c: "indexed_choice(K)" and z: "indexed_choice(csucc(K))"
    and p: "p\<in>P" and b: "\<And>x y. \<lbrakk>x\<in>P; y\<in>P; M(x,y)\<rbrakk> \<Longrightarrow> M(y,x)"
    and r: "joint_refinement(P,M)" and l: "no_long_antichain(csucc(K),P,M)"
    and h: "\<And>D. D\<subseteq>P \<Longrightarrow> orbit_lists(P,D,M)"
  shows "thinning(K,P,M)"
proof (unfold thinning_def, intro ballI impI)
  fix D assume v: "D\<in>Pow(P)" and a: "hits_all(P,D,M)"
  obtain d where d: "d\<in>D" using bspec[OF a[unfolded hits_all_def] p] by blast
  have sub: "P\<subseteq>{t\<in>P. touches(t,D,M)}"
  proof
    fix x assume x: "x\<in>P"
    have y: "touches(x,D,M)" by (unfold touches_def, rule bspec[OF a[unfolded hits_all_def] x])
    show "x\<in>{t\<in>P. touches(t,D,M)}" by (rule CollectI, rule x, rule y)
  qed
  have o: "orbit_lists(P,D,M)" by (rule h[OF PowD[OF v]])
  have g: "short_list(K,{t\<in>P. touches(t,D,M)},D,M)"
    by (rule two_lists_suffice[OF k c z d PowD[OF v] b r l o])
  show "short_list(K,P,D,M)" by (rule reduce_list[OF g sub])
qed

end
