theory Inspection_Budget
  imports "Weyl_Transport.Random_Inputs"
begin

section \<open>Before seeing the matched pair\<close>

text \<open>For a fixed price row the copies occupy disjoint parts of one period.\<close>

definition share :: "nat \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> real" where
  "share b a J i = (if i\<in>J then real (a i) / real (max b (sum a J)) else 0)"

lemma share_positive: "0 \<le> share b a J i" by (simp add: share_def)

lemma total_shares:
  assumes j: "finite J" and b: "0 < b"
  shows "sum (share b a J) J \<le> 1"
proof -
  have eq: "sum (share b a J) J = (\<Sum>i\<in>J. real (a i) / real (max b (sum a J)))"
    by (rule sum.cong[OF refl]) (simp add: share_def)
  have pos: "0 < real (max b (sum a J))" using b by simp
  have bound: "(\<Sum>i\<in>J. real (a i)) \<le> real (max b (sum a J))"
    by (subst of_nat_sum[symmetric], rule of_nat_mono, rule max.cobounded2)
  show ?thesis by (simp add: eq sum_divide_distrib[symmetric] divide_le_eq pos bound)
qed

lemma budget_row:
  assumes i: "finite I" and j: "finite J" and b: "0<b" and one: "inj_on pick I"
  shows "(\<Sum>u\<in>I. share b a J (pick u)) \<le> 1"
proof -
  have "sum (share b a J \<circ> pick) I = sum (share b a J) (pick ` I)"
    by (rule sum.reindex[OF one, symmetric])
  also have "\<dots> = sum (share b a J) (pick ` I \<inter> J)"
    by (rule sum.mono_neutral_right) (use i in \<open>auto simp: share_def\<close>)
  also have "\<dots> \<le> sum (share b a J) J"
    by (rule sum_mono2[OF j]) (auto simp: share_positive)
  also have "\<dots> \<le> 1" by (rule total_shares[OF j b])
  finally show ?thesis by (simp add: comp_def)
qed

text \<open>The next query is a function of the preceding answers in reverse
  order. Each answer is either zero or a fixed positive amount for that
  row. A stopped inspection can be padded with zero charges.\<close>

primrec invoice :: "('q \<Rightarrow> 'i \<Rightarrow> real) \<Rightarrow> (bool list \<Rightarrow> 'q) \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> 'i \<Rightarrow> real" where
  "invoice pay ask 0 h i = 0"
| "invoice pay ask (Suc b) h i = max (pay (ask h) i)
     (if pay (ask h) i = 0 then invoice pay ask b (False # h) i
      else invoice pay ask b (True # h) i)"

lemma invoice_nonneg:
  assumes a: "\<And>q i. 0 \<le> pay q i"
  shows "0 \<le> invoice pay ask b h i"
  by (cases b) (auto simp: le_max_iff_disj a)

theorem adaptive_maximum:
  assumes fin: "finite I" and nn: "\<And>q i. 0 \<le> pay q i" and cap: "\<And>q. sum (pay q) I \<le> 1"
  shows "sum (invoice pay ask b h) I \<le> 2^b - 1"
proof (induction b arbitrary: h)
  case 0
  then show ?case by simp
next
  case (Suc m)
  let ?q = "pay (ask h)"
  let ?l = "invoice pay ask m (False # h)"
  let ?r = "invoice pay ask m (True # h)"
  have l: "sum ?l I \<le> 2^m-1" and r: "sum ?r I \<le> 2^m-1" by (rule Suc.IH)+
  have point: "invoice pay ask (Suc m) h i \<le> ?q i + ?l i + ?r i" for i
  proof -
    have a: "0\<le>?l i" and b: "0\<le>?r i" by (rule invoice_nonneg[OF nn])+
    show ?thesis using a b nn[of "ask h" i] by (auto split: if_splits; linarith)
  qed
  have "sum (invoice pay ask (Suc m) h) I \<le> (\<Sum>i\<in>I. ?q i + ?l i + ?r i)"
    by (rule sum_mono) (rule point)
  also have "\<dots> = sum ?q I + sum ?l I + sum ?r I" by (simp add: sum.distrib)
  also have "\<dots> \<le> 2^(Suc m)-1" using l r cap[of "ask h"] unfolding power_Suc by linarith
  finally show ?case .
qed
end
