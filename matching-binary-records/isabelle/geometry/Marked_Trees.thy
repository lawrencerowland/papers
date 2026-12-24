theory Marked_Trees
  imports "Weyl_Transport.Random_Inputs"
begin

section \<open>A bounded metric on a marked tree\<close>

type_synonym 'a room = "nat + 'a list"
type_synonym 'a labels = "'a list \<Rightarrow> nat \<Rightarrow> real"

definition readings :: "'a labels \<Rightarrow> bool" where
  "readings F \<longleftrightarrow> (\<forall>xs i. 0 \<le> F xs i \<and> F xs i \<le> 1)"

definition adjacent :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "adjacent i j \<longleftrightarrow> i = Suc j \<or> j = Suc i"

definition nested :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "nested u v \<longleftrightarrow> take (length u) v = u \<or> take (length v) u = v"

definition link :: "'a labels \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> real" where
  "link F i u = (if i=0 then 28 else if i = 2 * length u + 1 then 36
          else if even i then 40 + 2 * F u ((i-2) div 2) else 50)"

fun table :: "'a labels \<Rightarrow> 'a room \<Rightarrow> 'a room \<Rightarrow> real" where
  "table F (Inl i) (Inl j) = (if i=j then 0 else if adjacent i j then 32 else 50)"
| "table F (Inl i) (Inr v) = link F i v"
| "table F (Inr u) (Inl j) = link F j u"
| "table F (Inr u) (Inr v) = (if u=v then 0 else if nested u v then 46 else 50)"

lemma mark_size [simp]: "link F (2*length u+1) u = 36" by (simp add: link_def)
lemma mark_read [simp]: "link F (2*i+2) u = 40+2*F u i"
  proof -
    have a: "2*i+2 \<noteq> 2*length u+1" by presburger
    show ?thesis by (simp only: link_def if_not_P[OF a]) (simp add: a)
  qed

lemma table_diag [simp]: "table F u u = 0" by (cases u) simp_all

lemma table_swap: "table F u v = table F v u"
  by (cases u; cases v; auto simp: adjacent_def nested_def)

lemma link_bounds:
  assumes f: "readings F"
  shows "link F i u = 28 \<or> link F i u = 36 \<or> (40 \<le> link F i u \<and> link F i u \<le> 42) \<or> link F i u = 50"
proof -
  have "0 \<le> F u ((i-2) div 2) \<and> F u ((i-2) div 2) \<le> 1" using f unfolding readings_def by blast
  then show ?thesis unfolding link_def by (auto split: if_splits; linarith)
qed

lemma bounds_table:
  assumes f: "readings F" and uv: "u \<noteq> v"
  shows "28 \<le> table F u v \<and> table F u v \<le> 50"
proof -
  have "28 \<le> link F i xs \<and> link F i xs \<le> 50" for i xs
    using link_bounds[OF f, of i xs] by linarith
  with uv show ?thesis by (cases u; cases v; auto)
qed

lemma table_triangle:
  assumes f: "readings F"
  shows "table F u v \<le> table F u w + table F w v"
  using bounds_table[OF f, of u v] bounds_table[OF f, of u w] bounds_table[OF f, of w v]
  by (cases "u=w"; cases "w=v"; cases "u=v"; simp; linarith)

end
