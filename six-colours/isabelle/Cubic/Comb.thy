theory Comb
  imports Bundle_Criterion
begin

section \<open>The base tree. Ports and vertical paths\<close>

type_synonym vertex = "node \<times> nat \<times> nat"
type_synonym link = "vertex \<times> bool"

fun live :: "vertex \<Rightarrow> bool" where
  "live (u,j,t) \<longleftrightarrow> j < degreeN \<and> t < height (length u)"

fun enabled :: "link \<Rightarrow> bool" where
  "enabled ((u,j,t),b) \<longleftrightarrow> live (u,j,t) \<and> (b \<longrightarrow> t=0 \<and> Suc j < degreeN)"

definition E :: "link set" where "E = {e. enabled e}"

lemma E_iff [simp]: "e\<in>E \<longleftrightarrow> enabled e" by (simp add: E_def)

fun tip :: "link \<Rightarrow> vertex" where
  "tip ((u,j,t),b) =
      (if b then (u,Suc j,t)
       else if Suc t = height (length u) then (u@[inv port j],0,0)
       else (u,j,Suc t))"

definition end_at where
  "end_at e b = (if b then tip e else fst e)"

fun parity :: "bool \<Rightarrow> vertex \<Rightarrow> bool" where
  "parity b (u,j,t) = (if b then even j else even t)"

definition tone :: "link \<Rightarrow> colour" where
  "tone e = (snd e, parity (snd e) (fst e))"

definition source :: "link \<Rightarrow> node" where
  "source e = fst (fst e)"

definition past :: "link \<Rightarrow> letter list" where
  "past e = component (tone e) (map fst (source e))"

lemma past_size [simp]: "length (past e) = length (source e)"
  by (simp add: past_def)

lemma even_height [simp]: "even (height n)"
  by (simp add: height_def)

lemma end_live:
  "e\<in>E \<Longrightarrow> live (end_at e b)"
  by (cases e) (auto simp: end_at_def degree_pos split: if_splits)

lemma parity_end:
  "e\<in>E \<Longrightarrow> parity (snd e) (end_at e b) = (snd (tone e) \<noteq> b)"
proof -
  obtain u j t a where g: "e=((u,j,t),a)" by (cases e) auto
  assume "e\<in>E"
  show ?thesis
  proof (cases "Suc t = height (length u)")
    case True
    have "even (Suc t)" by (simp only: True even_height)
    then have "\<not>even t" by simp
    then show ?thesis by (auto simp: g tone_def end_at_def True)
  next
    case False then show ?thesis by (auto simp: g tone_def end_at_def)
  qed
qed

lemma tip_unique:
  assumes e: "e\<in>E" and f: "f\<in>E" and axis: "snd e=snd f" and a: "tip e=tip f"
  shows "e=f"
proof -
  obtain u j t b where u: "e=((u,j,t),b)" by (cases e) auto
  obtain v k r c where v: "f=((v,k,r),c)" by (cases f) auto
  have jj: "j<degreeN" using e by (simp add: u)
  have kk: "k<degreeN" using f by (simp add: v)
  have same: "inv port j = inv port k \<Longrightarrow> j=k"
    by (metis jj kk port_inv)
  show ?thesis using a axis
    by (auto simp: u v split: if_splits) (use same in auto)
qed

lemma base_matching:
  assumes e: "e\<in>E" and f: "f\<in>E" and col: "tone e=tone f" and x: "end_at e b=end_at f c"
  shows "e=f \<and> b=c"
proof -
  have d: "snd e=snd f" using col unfolding tone_def by simp
  have v: "b=c" using parity_end[OF e, of b] parity_end[OF f, of c]
    by (simp only: col d x) auto
  have ef: "e=f"
  proof (cases b)
    case False
    have "fst e=fst f" using x v False by (simp add: end_at_def)
    then show ?thesis using d by (rule prod_eqI)
  next
    case True show ?thesis by (rule tip_unique[OF e f d]) (use x v True in \<open>simp add: end_at_def\<close>)
  qed
  show ?thesis using ef v by simp
qed

end
