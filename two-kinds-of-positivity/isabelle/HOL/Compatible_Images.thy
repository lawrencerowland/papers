theory Compatible_Images
  imports Back_And_Forth
begin

section \<open>A countable bit prescription and its image\<close>

type_synonym ('v,'a) bits = "('v \<times> 'a \<times> bool) set"

definition locations :: "('v,'a) bits \<Rightarrow> 'v set" where
  "locations p = fst ` p"

definition coherent :: "('v,'a) bits \<Rightarrow> bool" where
  "coherent p \<longleftrightarrow> countable p \<and> (\<forall>v i b c. (v,i,b)\<in>p \<longrightarrow> (v,i,c)\<in>p \<longrightarrow> b=c)"

definition shift_bits :: "('v \<Rightarrow> 'v) \<Rightarrow> ('v,'a) bits \<Rightarrow> ('v,'a) bits" where
  "shift_bits g p = (\<lambda>(v,i,b). (g v,i,b)) ` p"

lemma shifted [simp]: "(v,i,b)\<in>shift_bits g p \<longleftrightarrow> (\<exists>u. (u,i,b)\<in>p \<and> g u = v)"
  by (auto simp: shift_bits_def image_iff) (force intro!: bexI)

lemma loc_mem: "(v,i,b)\<in>p \<Longrightarrow> v\<in>locations p"
  unfolding locations_def by (rule image_eqI[of v fst "(v,i,b)"]) auto

lemma agrees_on_overlap:
  assumes valid: "coherent p" and inj: "inj g"
    and fresh: "\<forall>x\<in>locations p. g x\<in>locations p \<longrightarrow> g x=x"
  shows "coherent (p \<union> shift_bits g p)"
proof -
  have ct: "countable p" and un: "\<And>v i b c. (v,i,b)\<in>p \<Longrightarrow> (v,i,c)\<in>p \<Longrightarrow> b=c"
    using valid unfolding coherent_def by blast+
  have mixed: "\<And>v i b c. (v,i,b)\<in>p \<Longrightarrow> (v,i,c)\<in>shift_bits g p \<Longrightarrow> b=c"
  proof -
    fix v i b c assume a: "(v,i,b)\<in>p" and d: "(v,i,c)\<in>shift_bits g p"
    obtain u where u: "(u,i,c)\<in>p" "g u=v" using d by auto
    have "g u=u" using fresh loc_mem[OF u(1)] loc_mem[OF a] u(2) by blast
    then show "b=c" using a u un by metis
  qed
  have alone: "\<And>v i b c. (v,i,b)\<in>shift_bits g p \<Longrightarrow> (v,i,c)\<in>shift_bits g p \<Longrightarrow> b=c"
    using inj un unfolding shifted inj_def by blast
  have "countable (p \<union> shift_bits g p)" by (simp add: ct shift_bits_def)
  then show ?thesis unfolding coherent_def using mixed alone un by blast
qed

context column
begin

lemma compatible_extension:
  fixes e :: "'i::wellorder \<Rightarrow> 'v"
  assumes small: "\<And>i::'i. countable {..<i}" and onto: "surj e"
    and ct: "countable S" and base: "exhibits l r l r S f"
    and domain: "\<And>v. l v = 0 \<Longrightarrow> v \<in> S" and ran: "\<And>v. l v = 0 \<Longrightarrow> v \<in> f ` S"
    and fixed: "\<And>x. x\<in>S \<Longrightarrow> l x = h \<Longrightarrow> f x = x"
    and p: "coherent p" and leaves: "\<And>x. x\<in>locations p \<Longrightarrow> l x = h"
  shows "\<exists>g. bij g \<and> exhibits l r l r UNIV g \<and> (\<forall>v\<in>S. g v = f v) \<and>
          coherent (p \<union> shift_bits g p)"
proof -
  have cp: "countable (locations p)" using p unfolding coherent_def locations_def by auto
  obtain g where g: "bij g" "exhibits l r l r UNIV g" "\<forall>v\<in>S. g v = f v"
     "\<forall>x\<in>locations p. g x\<in>locations p \<longrightarrow> g x=x"
    using fresh_leaf_motion[OF small onto ct cp base domain ran leaves fixed] by blast
  have "coherent (p \<union> shift_bits g p)" by (rule agrees_on_overlap[OF p bij_is_inj[OF g(1)] g(4)])
  then show ?thesis using g by blast
qed

text \<open>One changed column suffices. Other coordinates of each deciding
  condition are held fixed. A statement includes its tuple of names.
  The decision, equivariance and consistency assumptions below are
  the uses of forcing theory.\<close>

theorem verdict_after_motion:
  fixes e :: "'i::wellorder \<Rightarrow> 'v"
    and force :: "('v,'a) bits \<Rightarrow> 't \<Rightarrow> bool \<Rightarrow> bool"
    and move :: "('v \<Rightarrow> 'v) \<Rightarrow> 't \<Rightarrow> 't"
    and verdict :: "'t \<Rightarrow> bool"
  assumes small: "\<And>i::'i. countable {..<i}" and onto: "surj e"
    and ct: "countable S" and base: "exhibits l r l r S f"
    and domain: "\<And>v. l v = 0 \<Longrightarrow> v \<in> S" and ran: "\<And>v. l v = 0 \<Longrightarrow> v \<in> f ` S"
    and fixed: "\<And>x. x\<in>S \<Longrightarrow> l x = h \<Longrightarrow> f x = x"
    and depends: "\<And>g. bij g \<Longrightarrow> exhibits l r l r UNIV g \<Longrightarrow>
                         (\<forall>x\<in>S. g x=f x) \<Longrightarrow> move g t=move f t"
    and decide: "\<exists>p. coherent p \<and> (\<forall>x\<in>locations p. l x=h) \<and>
                         force p t (verdict t) \<and> force p (move f t) (verdict (move f t))"
    and equiv: "\<And>p g b. bij g \<Longrightarrow> exhibits l r l r UNIV g \<Longrightarrow> (\<forall>x\<in>S. g x=f x) \<Longrightarrow>
                     force p t b \<Longrightarrow> force (shift_bits g p) (move g t) b"
    and consistent: "\<And>p q u b c. coherent (p\<union>q) \<Longrightarrow> force p u b \<Longrightarrow> force q u c \<Longrightarrow> b=c"
  shows "verdict (move f t) = verdict t"
proof -
  obtain p where p: "coherent p" "\<forall>x\<in>locations p. l x=h"
                         "force p t (verdict t)" "force p (move f t) (verdict (move f t))"
    using decide by blast
  obtain g where g: "bij g" "exhibits l r l r UNIV g" "\<forall>v\<in>S. g v = f v"
                    "coherent (p \<union> shift_bits g p)"
    using compatible_extension[OF small onto ct base domain ran fixed p(1) p(2)[rule_format]]
    by blast
  have tr: "force (shift_bits g p) (move f t) (verdict t)"
    using equiv[OF g(1,2,3) p(3)] by (simp only: depends[OF g(1,2,3)])
  show ?thesis by (rule consistent[OF g(4) p(4) tr])
qed

end
end
