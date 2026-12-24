section \<open>What the overlap calculation proves about a verdict\<close>
theory Symmetric_Verdicts imports Spare_Columns
begin

text \<open>Sending i to j is the row component of a group element.
  forces(s,i,b) stands for the decision that the red bit at i has
  truth value b. The premises used from forcing are simultaneous
  decision at a true disagreement, transport and consistency on
  conditions with a common extension.\<close>

lemma common_verdict:
  assumes h: "R(i)"
    and fixrow: "f\<in>bij(I,I)" "f`i=j"
    and b: "\<And>p. \<lbrakk>V(p,i,1); V(p,j,0)\<rbrakk> \<Longrightarrow> function(p) \<and>
       (\<exists>U\<in>Pow(J). inj(U,J-U)\<noteq>0 \<and> p\<subseteq>((I\<times>U)\<times>B)\<times>Z)"
    and yes: "\<lbrakk>R(i); \<not>R(j)\<rbrakk> \<Longrightarrow> \<exists>p. V(p,i,1) \<and> V(p,j,0)"
    and moved: "\<And>p t. \<lbrakk>V(p,i,1); t\<in>bij(J,J)\<rbrakk> \<Longrightarrow> V(shifted_assignment(E,f,t,p),f`i,1)"
    and conflict: "\<And>p q. \<lbrakk>V(p,j,0); V(q,j,1); function(p\<union>q)\<rbrakk> \<Longrightarrow> False"
  shows "R(j)"
proof (rule ccontr)
  assume no: "\<not>R(j)"
  obtain p where p: "V(p,i,1)" "V(p,j,0)" using yes[OF h no] by blast
  have g: "function(p)" by (rule conjunct1[OF b[OF p]])
  obtain U where u: "U\<subseteq>J" "inj(U,J-U)\<noteq>0" "p\<subseteq>((I\<times>U)\<times>B)\<times>Z"
    using conjunct2[OF b[OF p]] by blast
  obtain l where z: "l\<in>inj(U,J-U)" using u(2) by blast
  obtain t where t: "t\<in>bij(J,J)" "function(p\<union>shifted_assignment(E,f,t,p))"
    using spare_overlap[OF g u(3,1) z fixrow(1)] by blast
  have m: "V(shifted_assignment(E,f,t,p),j,1)" using moved[OF p(1) t(1)] by (simp only: fixrow(2))
  show False by (rule conflict[OF p(2) m t(2)])
qed


end
