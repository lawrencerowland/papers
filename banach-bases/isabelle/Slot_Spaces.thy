theory Slot_Spaces
 imports Coordinate_Parts Equal_Slots Row_Transfer
begin

context word_field
begin

section \<open>A coordinate for each stage, slot and letter\<close>

definition channel :: "[i,i,i,i]\<Rightarrow>i" where
  "channel(A,v,i,g) \<equiv> (\<lambda>a\<in>A. v`\<langle>i,g,a\<rangle>)"

definition put :: "[i,i,i,i,i,i]\<Rightarrow>i" where
  "put(M,J,A,h,g,w) \<equiv> (\<lambda>\<langle>i,k,a\<rangle>\<in>M\<times>J\<times>A. if i=h \<and> k=g then w`a else z0)"

definition install :: "[i,i,i,i,i]\<Rightarrow>i" where
  "install(M,J,A,P,f) \<equiv> (\<lambda>\<langle>i,k,a\<rangle>\<in>M\<times>J\<times>A. if k=fst(P`i) \<and> a=f`i then u1 else z0)"

definition slot_space :: "[i,i,i,i,i]\<Rightarrow>o" where
  "slot_space(M,J,A,W,V) \<equiv> subspace(A,W) \<and> subspace(M\<times>J\<times>A,V) \<and>
    (\<forall>i\<in>M. \<forall>g\<in>J. (\<forall>v\<in>V. channel(A,v,i,g)\<in>W) \<and> (\<forall>w\<in>W. put(M,J,A,i,g,w)\<in>V)) \<and>
    (\<forall>P\<in>M -> J\<times>J. \<forall>f\<in>M -> A. install(M,J,A,P,f)\<in>V)"

definition slot_spaces :: o where
  "slot_spaces \<equiv> (\<forall>A. \<exists>W. \<forall>M J. Ord(M) \<longrightarrow> Ord(J) \<longrightarrow>
      (\<exists>V. slot_space(M,J,A,W,V) \<and> free_on(M\<times>J\<times>A,V)))"

lemma ch_at [simp]: "a\<in>A \<Longrightarrow> channel(A,v,i,g)`a=v`\<langle>i,g,a\<rangle>"
  unfolding channel_def by simp

lemma triple_at: "\<lbrakk>i\<in>M; g\<in>J; a\<in>A\<rbrakk> \<Longrightarrow> \<langle>i,g,a\<rangle>\<in>M\<times>J\<times>A"
  by (rule SigmaI, assumption, rule SigmaI, assumption+)

lemma put_at:
  "\<lbrakk>i\<in>M; k\<in>J; a\<in>A\<rbrakk> \<Longrightarrow> put(M,J,A,h,g,w)`\<langle>i,k,a\<rangle>=(if i=h \<and> k=g then w`a else z0)"
  unfolding put_def by simp

lemma install_at:
  "\<lbrakk>i\<in>M; k\<in>J; a\<in>A\<rbrakk> \<Longrightarrow> install(M,J,A,P,f)`\<langle>i,k,a\<rangle>=(if k=fst(P`i) \<and> a=f`i then u1 else z0)"
  unfolding install_def by simp

lemma ch_diff:
  assumes i: "i\<in>M" and g: "g\<in>J"
  shows "channel(A,vdiff(M\<times>J\<times>A,v,w),i,g)=vdiff(A,channel(A,v,i,g),channel(A,w,i,g))"
  unfolding channel_def vdiff_def by (rule lam_cong, rule refl, simp add: i g)

lemma ch_plus:
  assumes i: "i\<in>M" and g: "g\<in>J"
  shows "channel(A,vplus(M\<times>J\<times>A,v,w),i,g)=vplus(A,channel(A,v,i,g),channel(A,w,i,g))"
  unfolding channel_def vplus_def by (rule lam_cong, rule refl, simp add: i g)

lemma ch_null:
  assumes i: "i\<in>M" and g: "g\<in>J"
  shows "channel(A,nullv(M\<times>J\<times>A),i,g)=nullv(A)"
  unfolding channel_def nullv_def by (rule lam_cong, rule refl, simp add: i g)

lemma ch_put_same:
  assumes h: "h\<in>M" and g: "g\<in>J" and w: "w\<in>A -> K"
  shows "channel(A,put(M,J,A,h,g,w),h,g)=w"
  unfolding channel_def by (simp add: put_at h g, rule eta[OF w])

lemma ch_put_off:
  assumes i: "i\<in>M" and k: "k\<in>J" and n: "\<not>(i=h \<and> k=g)"
  shows "channel(A,put(M,J,A,h,g,w),i,k)=nullv(A)"
  unfolding channel_def nullv_def by (rule lam_cong, rule refl, simp add: i k put_at n)

lemma ch_install:
  assumes i: "i\<in>M" and k: "k\<in>J"
  shows "channel(A,install(M,J,A,P,f),i,k)=
    (if k=fst(P`i) then unitv(A,f`i) else nullv(A))"
  unfolding channel_def unitv_def nullv_def
  proof (cases "k=fst(P`i)")
    case True
    have t: "fst(P`i)\<in>J" using True k by simp
    show "(\<lambda>a\<in>A. install(M,J,A,P,f)`\<langle>i,k,a\<rangle>)=
      (if k=fst(P`i) then (\<lambda>a\<in>A. if a=f`i then u1 else z0) else (\<lambda>a\<in>A. z0))" by (simp add: True install_at i t)
  next
    case False then show "(\<lambda>a\<in>A. install(M,J,A,P,f)`\<langle>i,k,a\<rangle>)=
      (if k=fst(P`i) then (\<lambda>a\<in>A. if a=f`i then u1 else z0) else (\<lambda>a\<in>A. z0))" by (simp add: install_at i k)
  qed

lemma ch_injective:
  assumes x: "x\<in>M\<times>J\<times>A -> K" and y: "y\<in>M\<times>J\<times>A -> K"
    and e: "\<And>i g. \<lbrakk>i\<in>M; g\<in>J\<rbrakk> \<Longrightarrow> channel(A,x,i,g)=channel(A,y,i,g)"
  shows "x=y"
proof (rule fun_extension[OF x y])
  fix t assume t: "t\<in>M\<times>J\<times>A"
  obtain i g a where i: "i\<in>M" and g: "g\<in>J" and a: "a\<in>A" and u: "t=\<langle>i,g,a\<rangle>" using t by blast
  have "channel(A,x,i,g)`a=channel(A,y,i,g)`a" by (simp only: e[OF i g])
  thus "x`t=y`t" by (simp only: ch_at[OF a] u)
qed


end

end
