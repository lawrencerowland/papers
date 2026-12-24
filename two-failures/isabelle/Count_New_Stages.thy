section \<open>New stages are short\<close>
theory Count_New_Stages imports First_Stages
begin

lemma distinct_stages:
  assumes s: "\<And>p q. \<lbrakk>p\<in>P; q\<in>P; M(p,q)\<rbrakk> \<Longrightarrow> M(q,p)"
    and x: "x\<in>P" "marks(P,x,i,A,M)" "Ord(i)"
    and y: "y\<in>P" "marks(P,y,j,A,M)" "Ord(j)"
    and h: "M(x,y)"
  shows "i=j"
proof -
  have a: "touches(y,A(i),M)" using x(2) y(1) h unfolding marks_def by blast
  have b: "touches(x,A(j),M)" using y(2) x(1) s[OF x(1) y(1) h] unfolding marks_def by blast
  have c: "i\<notin>j" using a y(2) unfolding marks_def enters_at_def by blast
  have d: "j\<notin>i" using b x(2) unfolding marks_def enters_at_def by blast
  show ?thesis using Ord_linear[OF x(3) y(3)] c d by blast
qed

theorem short_changes:
  assumes o: "Ord(I)" and a: "\<And>i. i\<in>I \<Longrightarrow> A(i)\<subseteq>P"
    and b: "\<And>p q. \<lbrakk>p\<in>P; q\<in>P; M(p,q)\<rbrakk> \<Longrightarrow> M(q,p)"
    and h: "joint_refinement(P,M)" and c: "indexed_choice(U)"
    and l: "no_long_antichain(U,P,M)"
  shows "inj(U,changes(P,I,A,M))=0"
proof (rule equals0I)
  fix f assume f: "f\<in>inj(U,changes(P,I,A,M))"
  have g: "\<And>i. i\<in>U \<Longrightarrow> f`i\<in>changes(P,I,A,M)" by (rule apply_type[OF inj_is_fun[OF f]], assumption)
  have v: "\<And>i. i\<in>U \<Longrightarrow> Ord(f`i)" by (rule Ord_in_Ord[OF o], use g in \<open>unfold changes_def, blast\<close>)
  have e: "\<And>i. i\<in>U \<Longrightarrow> \<exists>q\<in>P. marks(P,q,f`i,A,M)" by (rule mark_stage[OF o a b h g], assumption)
  obtain k where k: "k\<in>U->P" "\<forall>i\<in>U. marks(P,k`i,f`i,A,M)"
    using choose_indexed[where R="\<lambda>i q. marks(P,q,f`i,A,M)", OF c e] by blast
  obtain i j where i: "i\<in>U" and j: "j\<in>U" and z: "i\<noteq>j" "M(k`i,k`j)"
    using bspec[OF l[unfolded no_long_antichain_def] k(1)] by blast
  have r: "f`i=f`j" by (rule distinct_stages[OF b apply_type[OF k(1) i] bspec[OF k(2) i] v[OF i]
       apply_type[OF k(1) j] bspec[OF k(2) j] v[OF j] z(2)])
  show False by (rule notE[OF z(1) inj_apply_equality[OF f r i j]])
qed

end
