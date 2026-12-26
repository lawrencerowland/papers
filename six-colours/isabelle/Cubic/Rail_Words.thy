theory Rail_Words
  imports Finite_Obstruction
begin

section \<open>Three involutions and a holding letter\<close>

type_synonym turn = "bool option"
type_synonym letter = "turn option"
type_synonym colour = "bool \<times> bool"

fun push_turn :: "turn list \<Rightarrow> letter \<Rightarrow> turn list" where
  "push_turn xs None = xs"
| "push_turn [] (Some a) = [a]"
| "push_turn (x#xs) (Some a) = (if x=a then xs else a#x#xs)"

definition reduced :: "letter list \<Rightarrow> turn list" where
  "reduced w = rev (arrival push_turn [] w)"

lemma arrival_append [simp]:
  "arrival T s (u@v) = arrival T (arrival T s u) v"
  by (induction u arbitrary: s) simp_all

lemma stack_length:
  "length (arrival push_turn xs w) \<le> length xs + length w"
proof (induction w arbitrary: xs)
  case Nil then show ?case by simp
next
  case (Cons l w)
  have "length (push_turn xs l) \<le> Suc (length xs)"
    by (cases l, simp, cases xs) auto
  then show ?case using Cons.IH[of "push_turn xs l"] by simp
qed

lemma reduced_length: "length (reduced w) \<le> length w"
  using stack_length[of "[]" w] by (simp add: reduced_def)

lemma reduced_clean [simp]: "distinct_adj (reduced w)"
proof -
  have clean: "distinct_adj xs \<Longrightarrow> distinct_adj (arrival push_turn xs v)" for v xs
  proof (induction v arbitrary: xs)
    case Nil then show ?case by simp
  next
    case (Cons a v)
    have "distinct_adj (push_turn xs a)"
      using Cons.prems by (cases a, simp, cases xs) (auto dest: distinct_adj_ConsD)
    then show ?case by (simp add: Cons.IH)
  qed
  show ?thesis by (simp add: reduced_def clean)
qed

lemma cancellation:
  assumes hold: "\<And>s. U s None = s" and undo: "\<And>s a. U (U s (Some a)) (Some a) = s"
  shows "arrival U s w = arrival U s (map Some (reduced w))"
proof -
  let ?p = "\<lambda>xs. arrival U s (map Some (rev xs))"
  have step: "U (?p xs) a = ?p (push_turn xs a)" for xs a
    by (cases a, simp add: hold, cases xs) (auto simp: undo)
  have "arrival U (?p xs) v = ?p (arrival push_turn xs v)" for v xs
    by (induction v arbitrary: xs) (simp_all add: step)
  then show ?thesis using reduced_def by (metis list.map(1) arrival.simps(1) rev.simps(1))
qed

end
