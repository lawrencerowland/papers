section \<open>The first stage at which a test succeeds\<close>
theory First_Stages imports Covers
begin

text \<open>M is compatibility. A(i) is the family offered at stage i.
  A condition underneath a new test and a new offer still answers
  that stage, and is incompatible with everything offered earlier.\<close>

definition touches :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "touches(p,A,M) \<equiv> \<exists>q\<in>A. M(p,q)"

definition answered_by :: "[i,i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "answered_by(P,A,B,M) \<equiv> \<forall>p\<in>P. touches(p,A,M) \<longrightarrow> touches(p,B,M)"

definition enters_at :: "[i,i,i\<Rightarrow>i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "enters_at(p,i,A,M) \<equiv> touches(p,A(i),M) \<and> (\<forall>j\<in>i. \<not>touches(p,A(j),M))"

definition changes :: "[i,i,i\<Rightarrow>i,[i,i]\<Rightarrow>o]\<Rightarrow>i" where
  "changes(P,I,A,M) \<equiv> {i\<in>I. \<exists>p\<in>P. enters_at(p,i,A,M)}"

definition joint_refinement :: "[i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "joint_refinement(P,M) \<equiv> \<forall>p\<in>P. \<forall>q\<in>P. M(p,q) \<longrightarrow>
    (\<exists>v\<in>P. M(v,q) \<and> (\<forall>z\<in>P. M(v,z) \<longrightarrow> M(p,z) \<and> M(q,z)))"

definition no_long_antichain :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "no_long_antichain(U,P,M) \<equiv> \<forall>f\<in>U->P. \<exists>x\<in>U. \<exists>y\<in>U. x\<noteq>y \<and> M(f`x,f`y)"

lemma preserve_again:
  "\<lbrakk>answered_by(P,A,B,M); answered_by(P,B,C,M)\<rbrakk> \<Longrightarrow> answered_by(P,A,C,M)"
  unfolding answered_by_def by blast

lemma first_stage:
  assumes o: "Ord(I)" and v: "\<exists>i\<in>I. touches(p,A(i),M)"
  shows "\<exists>i\<in>I. enters_at(p,i,A,M)"
proof -
  let ?R = "\<lambda>i. i\<in>I \<and> touches(p,A(i),M)"
  let ?k = "\<mu> i. ?R(i)"
  have k: "?R(?k)" by (rule first_on_list[where R="\<lambda>i. touches(p,A(i),M)", OF o v])
  have z: "\<forall>j\<in>?k. \<not>touches(p,A(j),M)"
  proof (intro ballI notI)
    fix j assume j: "j\<in>?k" and h: "touches(p,A(j),M)"
    have x: "j\<in>I" by (rule Ord_trans[OF j conjunct1[OF k] o])
    have l: "?k\<subseteq>j" by (rule le_imp_subset[OF Least_le[where P="?R", OF conjI[OF x h] Ord_in_Ord[OF o x]]])
    show False by (rule mem_irrefl[OF subsetD[OF l j]])
  qed
  show ?thesis by (rule bexI[OF _ conjunct1[OF k]], unfold enters_at_def, rule conjI[OF conjunct2[OF k] z])
qed

lemma changed_cover:
  assumes o: "Ord(I)"
  shows "answered_by(P,\<Union>i\<in>I. A(i),\<Union>i\<in>changes(P,I,A,M). A(i),M)"
proof (unfold answered_by_def, intro ballI impI)
  fix p assume p: "p\<in>P" and g: "touches(p,\<Union>i\<in>I. A(i),M)"
  have h: "\<exists>i\<in>I. touches(p,A(i),M)" using g unfolding touches_def by blast
  obtain i where i: "i\<in>I" "enters_at(p,i,A,M)" using first_stage[OF o h] by blast
  have j: "i\<in>changes(P,I,A,M)" using p i unfolding changes_def by blast
  show "touches(p,\<Union>i\<in>changes(P,I,A,M). A(i),M)" using j i(2) unfolding enters_at_def touches_def by blast
qed

definition marks :: "[i,i,i,i\<Rightarrow>i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "marks(P,u,i,A,M) \<equiv> enters_at(u,i,A,M) \<and>
    (\<forall>v\<in>P. M(u,v) \<longrightarrow> touches(v,A(i),M))"

lemma mark_stage:
  assumes o: "Ord(I)" and a: "\<And>i. i\<in>I \<Longrightarrow> A(i)\<subseteq>P"
    and b: "\<And>p q. \<lbrakk>p\<in>P; q\<in>P; M(p,q)\<rbrakk> \<Longrightarrow> M(q,p)"
    and h: "joint_refinement(P,M)" and i: "i\<in>changes(P,I,A,M)"
  shows "\<exists>u\<in>P. marks(P,u,i,A,M)"
proof -
  have ii: "i\<in>I" using i unfolding changes_def by simp
  obtain p where p: "p\<in>P" "touches(p,A(i),M)" "\<forall>j\<in>i. \<not>touches(p,A(j),M)"
    using i unfolding changes_def enters_at_def by blast
  obtain q where q: "q\<in>A(i)" "M(p,q)" using p(2) unfolding touches_def by blast
  have qq: "q\<in>P" by (rule subsetD[OF a[OF ii] q(1)])
  obtain u where u: "u\<in>P" "M(u,q)" "\<forall>z\<in>P. M(u,z) \<longrightarrow> M(p,z) \<and> M(q,z)"
    using mp[OF bspec[OF bspec[OF h[unfolded joint_refinement_def] p(1)] qq] q(2)] by blast
  have v: "\<forall>j\<in>i. \<not>touches(u,A(j),M)"
  proof (intro ballI notI)
    fix j assume j: "j\<in>i" and w: "touches(u,A(j),M)"
    obtain z where z: "z\<in>A(j)" "M(u,z)" using w unfolding touches_def by blast
    have k: "j\<in>I" by (rule Ord_trans[OF j ii o])
    have y: "z\<in>P" by (rule subsetD[OF a[OF k] z(1)])
    have f: "M(p,z)" by (rule conjunct1[OF mp[OF bspec[OF u(3) y] z(2)]])
    have e: "touches(p,A(j),M)" unfolding touches_def by (rule bexI[OF _ z(1)], rule f)
    show False by (rule notE[OF bspec[OF p(3) j] e])
  qed
  have l: "\<forall>v\<in>P. M(u,v) \<longrightarrow> touches(v,A(i),M)"
  proof (intro ballI impI)
    fix z assume z: "z\<in>P" "M(u,z)"
    have m: "M(q,z)" by (rule conjunct2[OF mp[OF bspec[OF u(3) z(1)] z(2)]])
    show "touches(z,A(i),M)" unfolding touches_def by (rule bexI[OF _ q(1)], rule b[OF qq z(1) m])
  qed
  have r: "touches(u,A(i),M)" unfolding touches_def by (rule bexI[OF _ q(1)], rule u(2))
  show ?thesis by (rule bexI[OF _ u(1)], unfold marks_def enters_at_def, rule conjI[OF conjI[OF r v] l])
qed

end
