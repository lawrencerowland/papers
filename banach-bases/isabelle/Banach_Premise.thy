theory Banach_Premise
 imports Limit_Arithmetic Finite_Coordinates
begin

context real_field
begin
section \<open>Norm and sequential completeness\<close>

definition normed :: "[i,i,[i,i]\<Rightarrow>i,[i,i]\<Rightarrow>i,i]\<Rightarrow>o" where
  "normed(V,o,P,R,N) \<equiv> N\<in>V -> K \<and>
    (\<forall>x\<in>V. z0\<le>\<^sub>kN`x \<and> (N`x=z0 \<longleftrightarrow> x=o)) \<and>
    (\<forall>x\<in>V. \<forall>y\<in>V. N`P(x,y)\<le>\<^sub>kN`x+\<^sub>kN`y) \<and>
    (\<forall>a\<in>K. \<forall>x\<in>V. N`R(a,x)=mag(a)*\<^sub>k(N`x))"

definition cauchyV :: "[[i,i]\<Rightarrow>i,i,i]\<Rightarrow>o" where
  "cauchyV(D,N,s) \<equiv> (\<forall>\<epsilon>\<in>K. z0<\<^sub>k\<epsilon> \<longrightarrow> (\<exists>k\<in>nat. \<forall>i\<in>nat. \<forall>j\<in>nat.
     k\<le>i \<longrightarrow> k\<le>j \<longrightarrow> N`D(s`i,s`j)\<le>\<^sub>k\<epsilon>))"

definition tendsV :: "[[i,i]\<Rightarrow>i,i,i,i]\<Rightarrow>o" where
  "tendsV(D,N,s,x) \<equiv> (\<forall>\<epsilon>\<in>K. z0<\<^sub>k\<epsilon> \<longrightarrow> late(\<lambda>n. N`D(s`n,x)\<le>\<^sub>k\<epsilon>))"

definition completeV :: "[i,[i,i]\<Rightarrow>i,i]\<Rightarrow>o" where
  "completeV(V,D,N) \<equiv> \<forall>s\<in>nat -> V. cauchyV(D,N,s) \<longrightarrow> (\<exists>x\<in>V. tendsV(D,N,s,x))"

definition banach_on :: "[i,i,i]\<Rightarrow>o" where
  "banach_on(I,V,N) \<equiv> subspace(I,V) \<and>
    normed(V,nullv(I),\<lambda>x y. vplus(I,x,y),\<lambda>a x. vscale(I,a,x),N) \<and>
    completeV(V,\<lambda>x y. vdiff(I,x,y),N)"

definition function_bases :: o where
  "function_bases \<equiv> (\<forall>I V N. banach_on(I,V,N) \<longrightarrow> free_on(I,V))"

lemma function_free: "\<lbrakk>function_bases; banach_on(I,V,N)\<rbrakk> \<Longrightarrow> free_on(I,V)"
  unfolding function_bases_def by (drule spec, drule spec, drule spec, erule mp, assumption)
lemma cv_bound:
  "\<lbrakk>cauchyV(D,N,s); z0<\<^sub>k\<epsilon>\<rbrakk> \<Longrightarrow> \<exists>k\<in>nat. \<forall>i\<in>nat. \<forall>j\<in>nat. k\<le>i \<longrightarrow> k\<le>j \<longrightarrow> N`D(s`i,s`j)\<le>\<^sub>k\<epsilon>"
  unfolding cauchyV_def by (blast dest: ktr)
lemma cv_late:
  assumes c: "cauchyV(D,N,s)" and e: "z0<\<^sub>k\<epsilon>"
  shows "late(\<lambda>i. late(\<lambda>j. N`D(s`i,s`j)\<le>\<^sub>k\<epsilon>))"
proof -
  obtain k where k: "k\<in>nat" and h: "\<forall>i\<in>nat. \<forall>j\<in>nat. k\<le>i \<longrightarrow> k\<le>j \<longrightarrow> N`D(s`i,s`j)\<le>\<^sub>k\<epsilon>"
    using cv_bound[OF c e] by blast
  show ?thesis by (rule late_rule[OF k], rule late_rule[OF k], use h in blast)
qed


end

end
