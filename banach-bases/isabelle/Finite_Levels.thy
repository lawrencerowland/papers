theory Finite_Levels
 imports Tagged_Arrays
begin

section \<open>All finite traces determine any finite set of subsets\<close>

definition traces :: "[i,i]\<Rightarrow>i" where
  "traces(A,S) \<equiv> {t\<in>tests(A). \<exists>x\<in>S. x\<inter>fst(t)=snd(t)}"
lemma traces_ok: "traces(A,S)\<in>Pow(tests(A))" unfolding traces_def by blast

lemma traces_sub:
  assumes s: "S\<in>Fin(Pow(A))" and u: "U\<in>Fin(Pow(A))" and e: "traces(A,S)\<subseteq>traces(A,U)"
  shows "S\<subseteq>U"
proof (rule subsetI)
  fix x assume x: "x\<in>S"
  have xu: "x\<in>S\<union>U" using x by blast
  obtain t where t: "t\<in>tests(A)" and a: "isolates(t,S\<union>U,x)"
    using test_exists[OF Fin_UnI[OF s u] xu] by blast
  have h: "t\<in>traces(A,S)" using t a x unfolding traces_def isolates_def by blast
  show "x\<in>U" using a subsetD[OF e h] unfolding traces_def isolates_def by (blast 7)
qed

lemma traces_inj:
  "\<lbrakk>S\<in>Fin(Pow(A)); U\<in>Fin(Pow(A)); traces(A,S)=traces(A,U)\<rbrakk> \<Longrightarrow> S=U"
  by (rule equalityI, rule traces_sub, assumption+, simp, rule traces_sub, assumption+, simp)

definition level :: "[i,i,i,i]\<Rightarrow>i" where
  "level(X,e,v,d) \<equiv> {x\<in>X. d\<in>e`(v`x)}"
definition levels_finite :: "[i,i,i,i]\<Rightarrow>o" where
  "levels_finite(X,T,e,v) \<equiv> (\<forall>d\<in>T. level(X,e,v,d)\<in>Fin(X))"
definition level_code :: "[i,i,i,i]\<Rightarrow>i" where
  "level_code(A,T,e,v) \<equiv> rows(T,tests(A),\<lambda>d. traces(A,level(Pow(A),e,v,d)))"

lemma level_entry:
  "d\<in>T \<Longrightarrow> entry(level_code(A,T,e,v),d)=traces(A,level(Pow(A),e,v,d))"
  unfolding level_code_def by (rule entry_rows, assumption, rule traces_ok)

lemma level_code_injective:
  assumes e: "e\<in>inj(K,Pow(T))" and v: "v\<in>Pow(A) -> K" and w: "w\<in>Pow(A) -> K"
    and f: "levels_finite(Pow(A),T,e,v)" and g: "levels_finite(Pow(A),T,e,w)"
    and h: "level_code(A,T,e,v)=level_code(A,T,e,w)"
  shows "v=w"
proof -
  let ?X="Pow(A)"
  have l: "\<And>d. d\<in>T \<Longrightarrow> level(?X,e,v,d)=level(?X,e,w,d)"
  proof -
    fix d assume d: "d\<in>T"
    show "level(?X,e,v,d)=level(?X,e,w,d)" by (rule traces_inj[OF bspec[OF f[unfolded levels_finite_def] d]
         bspec[OF g[unfolded levels_finite_def] d]], subst level_entry[where T=T, OF d, symmetric],
         subst h, rule level_entry[OF d])
  qed
  show ?thesis
  proof (rule fun_extension[OF v w])
    fix x assume x: "x\<in>?X"
    note a=apply_type[OF v x] and b=apply_type[OF w x]
    have q: "\<And>d. d\<in>T \<Longrightarrow> (d\<in>e`(v`x) \<longleftrightarrow> d\<in>e`(w`x))"
    proof -
      fix d assume d: "d\<in>T"
      have "x\<in>level(?X,e,v,d) \<longleftrightarrow> x\<in>level(?X,e,w,d)" by (simp only: l[OF d])
      thus "d\<in>e`(v`x) \<longleftrightarrow> d\<in>e`(w`x)" by (simp add: level_def PowD[OF x])
    qed
    have r: "e`(v`x)=e`(w`x)" using q apply_type[OF inj_is_fun[OF e] a] apply_type[OF inj_is_fun[OF e] b] by blast
    show "v`x=w`x" by (rule inj_apply_equality[OF e r a b])
  qed
qed

lemma levels_small:
  assumes e: "e\<in>inj(K,Pow(T))" and v: "V\<subseteq>Pow(A) -> K" and f: "\<And>u. u\<in>V \<Longrightarrow> levels_finite(Pow(A),T,e,u)"
  shows "V \<lesssim> Pow(T\<times>tests(A))"
proof -
  have i: "(\<lambda>u\<in>V. level_code(A,T,e,u))\<in>inj(V,Pow(T\<times>tests(A)))"
  proof (unfold inj_def, rule CollectI, rule lam_type, unfold level_code_def, rule rows_Pow, intro ballI impI)
    fix x y assume x: "x\<in>V" and y: "y\<in>V"
    let ?r="\<lambda>u. rows(T,tests(A),\<lambda>d. traces(A,level(Pow(A),e,u,d)))"
    assume a: "(\<lambda>u\<in>V. ?r(u))`x=(\<lambda>u\<in>V. ?r(u))`y"
    show "x=y" by (rule level_code_injective[OF e subsetD[OF v x] subsetD[OF v y] f[OF x] f[OF y]],
          unfold level_code_def, use a in \<open>simp only: beta[OF x] beta[OF y]\<close>)
  qed
  show ?thesis using i unfolding lepoll_def by blast
qed

section \<open>Picking using only the restriction to one block\<close>

definition visible :: "[i,i,i,i]\<Rightarrow>i" where
  "visible(C,T,e,v) \<equiv> {d\<in>T. level(C,e,v,d)\<noteq>0}"
definition level_pick :: "[i,i,i,i,i,i,i]\<Rightarrow>i" where
  "level_pick(A,T,e,r,q,C,v) \<equiv> test_pick(A,q,level(C,e,v,earliest(r,visible(C,T,e,v))))"

lemma level_cong:
  assumes h: "\<And>x. x\<in>C \<Longrightarrow> v`x=w`x"
  shows "level(C,e,v,d)=level(C,e,w,d)"
  unfolding level_def by (rule Collect_cong, rule refl, simp only: h)

lemma level_pick_local:
  assumes h: "\<And>x. x\<in>C \<Longrightarrow> v`x=w`x"
  shows "level_pick(A,T,e,r,q,C,v)=level_pick(A,T,e,r,q,C,w)"
  unfolding level_pick_def visible_def by (simp only: level_cong[OF h])

lemma level_pick_in:
  assumes r: "well_ord(T,r)" and q: "well_ord(tests(A),q)" and e: "e\<in>inj(K,Pow(T))"
    and z: "z\<in>K" and empty: "e`z=0"
    and c: "C\<subseteq>Pow(A)" and v: "v\<in>Pow(A) -> K" and f: "levels_finite(Pow(A),T,e,v)"
    and a: "\<exists>x\<in>C. v`x\<noteq>z"
  shows "level_pick(A,T,e,r,q,C,v)\<in>C"
proof -
  obtain x where x: "x\<in>C" and n: "v`x\<noteq>z" using a by blast
  note t=apply_type[OF v subsetD[OF c x]]
  have nz: "e`(v`x)\<noteq>0" using inj_apply_equality[OF e _ t z] empty n by auto
  obtain d where d: "d\<in>e`(v`x)" using nz by blast
  have dh: "d\<in>T" using d apply_type[OF inj_is_fun[OF e] t] by blast
  have ne: "visible(C,T,e,v)\<noteq>0" unfolding visible_def level_def using d x dh by blast
  let ?j="earliest(r,visible(C,T,e,v))"
  have m: "?j\<in>visible(C,T,e,v)" by (rule earliest_in[OF r _ ne], unfold visible_def, blast)
  have j: "?j\<in>T" and p: "level(C,e,v,?j)\<noteq>0" using m unfolding visible_def by blast+
  have sub: "level(C,e,v,?j)\<subseteq>level(Pow(A),e,v,?j)" using c unfolding level_def by blast
  have fin: "level(C,e,v,?j)\<in>Fin(Pow(A))" by (rule Fin_subset[OF sub bspec[OF f[unfolded levels_finite_def] j]])
  have inC: "level(C,e,v,?j)\<subseteq>C" unfolding level_def by blast
  show ?thesis unfolding level_pick_def by (rule subsetD[OF inC test_pick_in[OF q fin p]])
qed

end
