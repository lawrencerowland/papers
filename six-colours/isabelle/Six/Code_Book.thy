theory Code_Book
  imports Code_Grid
begin

section \<open>One address for each entry of the finite list\<close>

definition exchange_names :: "ax \<Rightarrow> ax \<Rightarrow> ax" where
  "exchange_names i j = (if j=i then next_ax i else if j=next_ax i then i else j)"

lemma names_first [simp]: "exchange_names i i = next_ax i"
  by (simp add: exchange_names_def)

lemma names_last [simp]: "exchange_names i (third_ax i) = third_ax i"
  by (simp add: exchange_names_def)

lemma names_surj: "surj (exchange_names i)"
unfolding surj_def
proof (rule allI)
  fix y
  show "\<exists>x. y = exchange_names i x"
    by (rule exI[of _ "exchange_names i y"]) (auto simp: exchange_names_def)
qed

locale codebook =
  fixes L :: "(ax \<times> grid set) set" and m :: nat and lab :: "(ax \<times> grid set) \<Rightarrow> nat"
  assumes good: "family L"
    and pos: "0<m"
    and bounds: "\<And>p. p\<in>L \<Longrightarrow> 0<lab p \<and> lab p < m"
    and unique: "inj_on lab L"
begin

abbreviation M :: int where "M \<equiv> int m"
abbreviation slot :: "ax \<Rightarrow> grid set \<Rightarrow> nat" where "slot i U \<equiv> lab (i,U)"

lemma M_pos [simp]: "0<M" using pos by simp

definition center :: "grid \<Rightarrow> grid" where
  "center v i = v i * (2*M)"

definition central :: "grid \<Rightarrow> bool" where
  "central c \<longleftrightarrow> (\<forall>l. c l mod M = 0)"

definition lane :: "ax \<Rightarrow> grid \<Rightarrow> bool" where
  "lane i c \<longleftrightarrow> (\<forall>l. l \<noteq> i \<longrightarrow> c l mod M = 0)"

definition decoded :: "grid \<Rightarrow> grid" where
  "decoded c l = c l div (2*M)"

definition marked :: "grid \<Rightarrow> ax \<Rightarrow> bool" where
  "marked c i \<longleftrightarrow> lane (third_ax i) c \<and> c (third_ax i) mod M \<noteq> 0 \<and>
     (\<exists>U. (i,U)\<in>L \<and> int (slot i U)=c (third_ax i) mod M \<and> decoded c\<in>U)"

definition rename_at :: "grid \<Rightarrow> ax \<Rightarrow> ax" where
  "rename_at c = (if \<exists>i. marked c i then exchange_names (SOME i. marked c i) else id)"

lemma names_onto: "surj (rename_at c)"
  by (simp add: rename_at_def names_surj)

lemma central_names: "central c \<Longrightarrow> rename_at c = id"
  unfolding rename_at_def marked_def central_def by simp

lemma lane_mark:
  assumes a: "lane k c" and b: "marked c i"
  shows "third_ax i = k"
  using a b unfolding lane_def marked_def by auto

lemma lane_names:
  assumes a: "lane k c"
  shows "rename_at c k = k"
proof (cases "\<exists>i. marked c i")
  case False then show ?thesis by (simp add: rename_at_def)
next
  case True
  let ?i = "SOME i. marked c i"
  have e: "third_ax ?i=k" by (rule lane_mark[OF a someI_ex[OF True]])
  have "exchange_names ?i k = k" by (simp only: e[symmetric] names_last)
  then show ?thesis by (simp only: rename_at_def True if_True)
qed

lemma lane_unique:
  assumes a: "lane (third_ax i) c"
  shows "rename_at c = (if marked c i then exchange_names i else id)"
proof (cases "\<exists>t. marked c t")
  case False then show ?thesis by (auto simp: rename_at_def)
next
  case True
  have b: "marked c (SOME t. marked c t)" by (rule someI_ex[OF True])
  have e: "(SOME t. marked c t) = i" by (rule code_third_inj[OF lane_mark[OF a b]])
  show ?thesis using b by (simp only: rename_at_def True if_True e)
qed
end

end
