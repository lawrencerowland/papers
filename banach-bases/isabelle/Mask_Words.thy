theory Mask_Words
 imports Row_Transfer Row_Rank Finite_Coordinates
begin

context word_field
begin

section \<open>Finite tests on a set of coded addresses\<close>

definition passed :: "[i,i,i]\<Rightarrow>i" where
  "passed(X,p,t) \<equiv> {x\<in>X. p`x \<inter> fst(t)=snd(t)}"

lemma passed_sub: "passed(X,p,t)\<subseteq>X" unfolding passed_def by blast

lemma single_test:
  assumes p: "p\<in>inj(X,Pow(I))" and d: "Finite(D)" and s: "D\<subseteq>X" and x: "x\<in>D"
  shows "\<exists>t\<in>tests(I). passed(X,p,t)\<inter>D={x}"
proof -
  let ?E="{p`y. y\<in>D}"
  have a: "\<And>y. y\<in>D \<Longrightarrow> p`y\<in>Pow(I)" by (rule apply_type[OF inj_is_fun[OF p] subsetD[OF s]], assumption)
  have f: "?E\<in>Fin(Pow(I))" by (rule Finite_Fin, rule Finite_RepFun[OF d], rule subsetI, erule RepFunE, hypsubst, rule a, assumption)
  obtain t where t: "t\<in>tests(I)" and i: "isolates(t,?E,p`x)"
    using test_exists[OF f RepFunI[OF x, where f="\<lambda>x. p`x"]] by blast
  have h: "p`x \<inter> fst(t)=snd(t)" and u: "\<forall>z\<in>?E. z\<inter>fst(t)=snd(t) \<longrightarrow> z=p`x"
    using i unfolding isolates_def by blast+
  have eq: "passed(X,p,t)\<inter>D={x}"
  proof (rule equalityI, rule subsetI)
    fix y assume y: "y\<in>passed(X,p,t)\<inter>D"
    have a: "y\<in>D" and b: "p`y\<inter>fst(t)=snd(t)" using y unfolding passed_def by blast+
    have "p`y=p`x" by (rule mp[OF bspec[OF u RepFunI[OF a]] b])
    hence "y=x" by (rule inj_apply_equality[OF p _ subsetD[OF s a] subsetD[OF s x]])
    thus "y\<in>{x}" by simp
  next
    show "{x}\<subseteq>passed(X,p,t)\<inter>D" using s x h unfolding passed_def by blast
  qed
  show ?thesis using t eq by blast
qed

definition maskv :: "[i,i,i,i]\<Rightarrow>i" where
  "maskv(X,A,U,f) \<equiv> (\<lambda>w\<in>X\<times>A. if fst(w)\<in>U \<and> f`fst(w)=snd(w) then u1 else z0)"

definition mask_host :: "[i,i,i]\<Rightarrow>o" where
  "mask_host(X,A,V) \<equiv> (\<forall>U\<in>Pow(X). \<forall>f\<in>X -> A. maskv(X,A,U,f)\<in>V)"

lemma mask_fun: "maskv(X,A,U,f)\<in>X\<times>A -> K" unfolding maskv_def by (rule lam_type, auto)

lemma mask_at:
  "\<lbrakk>x\<in>X; a\<in>A\<rbrakk> \<Longrightarrow> maskv(X,A,U,f)`\<langle>x,a\<rangle>=(if x\<in>U \<and> f`x=a then u1 else z0)"
  unfolding maskv_def by simp

lemma mask_in:
  "\<lbrakk>mask_host(X,A,V); U\<subseteq>X; f\<in>X -> A\<rbrakk> \<Longrightarrow> maskv(X,A,U,f)\<in>V"
  unfolding mask_host_def by blast

definition mask_diff :: "[i,i,i,i,i]\<Rightarrow>i" where
  "mask_diff(X,A,U,f,g) \<equiv> vdiff(X\<times>A,maskv(X,A,U,f),maskv(X,A,U,g))"

lemma mask_diff_in:
  assumes v: "subspace(X\<times>A,V)" and h: "mask_host(X,A,V)" and u: "U\<subseteq>X"
    and f: "f\<in>X -> A" and g: "g\<in>X -> A"
  shows "mask_diff(X,A,U,f,g)\<in>V"
  unfolding mask_diff_def by (rule sb_d[OF v mask_in[OF h u f] mask_in[OF h u g]])

lemma mask_cut:
  "mask_diff(X,A,U,f,g)=mask_diff(X,A,U\<inter>mismatch(X,f,g),f,g)"
proof (unfold mask_diff_def, rule fun_extension[OF vd_ok[OF mask_fun mask_fun] vd_ok[OF mask_fun mask_fun]])
  fix w assume w: "w\<in>X\<times>A"
  obtain x a where x: "x\<in>X" and a: "a\<in>A" and eq: "w=\<langle>x,a\<rangle>" using w by blast
  show "vdiff(X\<times>A,maskv(X,A,U,f),maskv(X,A,U,g))`w =
   vdiff(X\<times>A,maskv(X,A,U\<inter>mismatch(X,f,g),f),maskv(X,A,U\<inter>mismatch(X,f,g),g))`w"
    using x a by (cases "f`x=g`x", auto simp add: eq mask_at mismatch_def)
qed

lemma mask_separates:
  assumes x: "x\<in>mismatch(X,f,g)" and f: "f\<in>X -> A" and eq: "U\<inter>mismatch(X,f,g)={y}"
  shows "mask_diff(X,A,U,f,g)`\<langle>x,f`x\<rangle>=(if x=y then u1 else z0)"
proof -
  have i: "x\<in>X" and n: "g`x\<noteq>f`x" using x unfolding mismatch_def by auto
  have a: "f`x\<in>A" by (rule apply_type[OF f i])
  have aux: "x\<in>U\<inter>mismatch(X,f,g) \<longleftrightarrow> x=y" by (simp only: eq singleton_iff)
  have u: "x\<in>U \<longleftrightarrow> x=y" using x aux by blast
  show ?thesis unfolding mask_diff_def by (simp add: i a n mask_at u, use n in auto)
qed


end

end
