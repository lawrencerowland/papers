theory Hamming_Step
  imports ZF
begin

section \<open>A radius constraint and a single-coordinate change\<close>

definition mismatch :: "[i,i,i] \<Rightarrow> i" where
  "mismatch(I,v,w) \<equiv> {j\<in>I. v`j\<noteq>w`j}"

definition chart :: "[i,i,i] \<Rightarrow> i" where
  "chart(I,D,h) \<equiv> {v\<in>I -> D. Finite(mismatch(I,h,v))}"

definition covers :: "[i,i,i,i] \<Rightarrow> o" where
  "covers(I,S,r,v) \<equiv> \<forall>x\<in>S. mismatch(I,v,x) \<lesssim> r"

definition centres :: "[i,i,i,i,i] \<Rightarrow> i" where
  "centres(I,D,h,S,r) \<equiv> {v\<in>chart(I,D,h). covers(I,S,r,v)}"

lemma mismatch_swap: "mismatch(I,x,y)=mismatch(I,y,x)"
  unfolding mismatch_def by auto

lemma patch_word:
  assumes z: "z\<in>chart(I,D,h)" and x: "x\<in>chart(I,D,h)" and j: "j\<in>I"
  shows "z(j:=x`j)\<in>chart(I,D,h)"
proof -
  have zt: "z\<in>I -> D" and zf: "Finite(mismatch(I,h,z))" using z unfolding chart_def by blast+
  have xt: "x\<in>I -> D" using x unfolding chart_def by blast
  have u: "z(j:=x`j)\<in>I -> D" by (rule update_type[OF zt j apply_type[OF xt j]])
  have sub: "mismatch(I,h,z(j:=x`j))\<subseteq>cons(j,mismatch(I,h,z))"
    unfolding mismatch_def by auto
  show ?thesis unfolding chart_def by (rule CollectI, rule u, rule subset_Finite[OF sub Finite_cons[OF zf]])
qed

lemma step_distance:
  assumes diff: "z`j\<noteq>x`j" and hit: "w`j=x`j" and j: "j\<in>I"
    and k: "mismatch(I,z,w) \<lesssim> succ(n)"
  shows "mismatch(I,z(j:=x`j),w) \<lesssim> n"
proof -
  let ?E = "mismatch(I,z(j:=x`j),w)"
  have fresh: "j\<notin>?E" using hit unfolding mismatch_def by auto
  have eq: "cons(j,?E)=mismatch(I,z,w)" using j diff hit unfolding mismatch_def by auto
  have "cons(j,?E) \<lesssim> cons(n,n)" using k by (simp only: eq succ_def)
  thus ?thesis by (rule cons_lepoll_consD[OF _ fresh mem_not_refl])
qed

lemma strict_loss:
  assumes r: "r\<in>nat" and small: "B \<lesssim> r" and big: "r \<lesssim> A"
    and s: "A\<subseteq>B" and b: "b\<in>B" and fresh: "b\<notin>A"
  shows False
proof -
  have add: "succ(r) \<lesssim> cons(b,A)" unfolding succ_def by (rule cons_lepoll_cong[OF big fresh])
  have sub: "cons(b,A)\<subseteq>B" using s b by blast
  have "succ(r) \<lesssim> r" by (rule lepoll_trans[OF add lepoll_trans[OF subset_imp_lepoll[OF sub] small]])
  thus False by (rule succ_lepoll_natE[OF _ r])
qed

lemma outside_needs_hit:
  assumes r: "r\<in>nat" and cap: "mismatch(I,w,x) \<lesssim> r" and high: "r \<lesssim> mismatch(I,z,x)"
    and changed: "b\<in>mismatch(I,z,w)" and far: "b\<notin>mismatch(I,z,x)"
  shows "\<exists>j\<in>mismatch(I,z,x). w`j=x`j"
proof (rule ccontr)
  assume no: "\<not> (\<exists>j\<in>mismatch(I,z,x). w`j=x`j)"
  then have sub: "mismatch(I,z,x)\<subseteq>mismatch(I,w,x)" unfolding mismatch_def by auto
  have "b\<in>mismatch(I,w,x)" using changed far unfolding mismatch_def by auto
  thus False by (rule strict_loss[OF r cap high sub _ far])
qed

lemma mismatch_finite:
  assumes z: "z\<in>chart(I,D,h)" and x: "x\<in>chart(I,D,h)"
  shows "Finite(mismatch(I,z,x))"
proof -
  have f: "Finite(mismatch(I,h,z) \<union> mismatch(I,h,x))" using z x unfolding chart_def by auto
  have "mismatch(I,z,x)\<subseteq>mismatch(I,h,z) \<union> mismatch(I,h,x)" unfolding mismatch_def by auto
  thus ?thesis by (rule subset_Finite[OF _ f])
qed

lemma finite_many_parts:
  fixes F :: "i \<Rightarrow> i"
  assumes i: "Finite(J)" and pieces: "\<And>j. j\<in>J \<Longrightarrow> Finite(F(j))"
  shows "Finite(\<Union>j\<in>J. F(j))"
  by (rule Finite_Union[OF _ Finite_RepFun[OF i]]) (blast intro: pieces)

end
