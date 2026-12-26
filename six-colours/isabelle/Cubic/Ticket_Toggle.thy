theory Ticket_Toggle
  imports Rare_Short_Words
begin

section \<open>Change one switch bit while preserving the route\<close>

definition change_bit :: "'a \<Rightarrow> 'a switches \<Rightarrow> 'a switches" where
  "change_bit m b = b(m:= \<not>b m)"

fun change_ticket :: "'a \<Rightarrow> 'a ticket \<Rightarrow> 'a ticket" where
  "change_ticket m None = None"
| "change_ticket m (Some (j,b,c)) = Some (j,change_bit m b,c)"

lemma change_twice [simp]: "change_ticket m (change_ticket m l) = l"
  by (cases l rule: reverse_ticket.cases) (auto simp: change_bit_def)

lemma change_command [simp]: "command (change_ticket m l) = command l"
  by (cases l rule: reverse_ticket.cases) simp_all

lemma change_mass [simp]: "ticket_mass (change_ticket m l) = ticket_mass l"
  by (cases l rule: reverse_ticket.cases) simp_all

definition change_row where
  "change_row i m a = a(i:=change_ticket m (a i))"

lemma row_changed [simp]: "change_row i m a i = change_ticket m (a i)"
  by (simp add: change_row_def)

lemma row_twice [simp]: "change_row i m (change_row i m a) = a"
  by (simp add: change_row_def)

lemma row_command [simp]: "(\<lambda>j. command (change_row i m a j)) = (\<lambda>j. command (a j))"
  by (rule ext) (simp add: change_row_def)

lemma row_mass [simp]: "independent ticket_mass (change_row i m a) = independent ticket_mass a"
  unfolding independent_def by (rule prod.cong) (auto simp: change_row_def)

fun toggle :: "nat \<Rightarrow> colour \<Rightarrow> 'a \<Rightarrow> 'a script \<Rightarrow> 'a script" where
  "toggle h i m [] = []"
| "toggle 0 i m (a#w) = change_row i m a # w"
| "toggle (Suc h) i m (a#w) = a # toggle h i m w"

lemma toggle_twice [simp]: "toggle h i m (toggle h i m w) = w"
  by (induction h i m w rule: toggle.induct) simp_all

lemma toggle_route [simp]: "trajectory (toggle h i m w) = trajectory w"
  by (induction h i m w rule: toggle.induct) (simp_all add: trajectory_def)

lemma toggle_mass [simp]: "Q (toggle h i m w) = Q w"
  by (induction h i m w rule: toggle.induct) simp_all

definition scripts :: "directions list \<Rightarrow> 'a script set" where
  "scripts z = {w. trajectory w = z}"

lemma in_scripts [simp]: "w\<in>scripts z \<longleftrightarrow> trajectory w=z" by (simp add: scripts_def)

lemma scripts_length: "w\<in>scripts z \<Longrightarrow> length w=length z"
  by (metis trajectory_length in_scripts)

lemma scripts_finite [simp]: "finite (scripts z :: 'a::finite script set)"
  by (rule finite_subset[of _ "wordsN (length z)"]) (auto intro: scripts_length)

lemma toggle_sum:
  fixes f :: "'a::finite script \<Rightarrow> real"
  assumes "\<And>w. w\<in>scripts z \<Longrightarrow> f (toggle h i m w) = - f w"
  shows "(\<Sum>w\<in>scripts z. Q w * f w) = 0"
proof -
  let ?A = "scripts z"
  have "(\<Sum>w\<in>?A. Q w * f w) = (\<Sum>w\<in>?A. - (Q w * f w))"
    by (rule sum.reindex_bij_witness[where i="toggle h i m" and j="toggle h i m"])
       (auto simp: assms)
  then show ?thesis by (simp add: sum_negf)
qed

end
