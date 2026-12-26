theory Rail_Permutations
  imports Ticket_Toggle
begin

section \<open>The switches on a line of pairs\<close>

fun flip_at :: "(nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a ticket \<Rightarrow> nat \<Rightarrow> bool" where
  "flip_at code t None u = False"
| "flip_at code t (Some (j,b,c)) u = (b (code t) \<noteq> c (code u))"

definition bit_out where
  "bit_out code t l u b = (b \<noteq> flip_at code t l u)"

lemma reverse_flip:
  "flip_at code u (reverse_ticket l) t = flip_at code t l u"
  by (cases l rule: reverse_ticket.cases) auto

lemma reverse_command [simp]:
  "command (reverse_ticket l) = command l"
  by (cases l rule: reverse_ticket.cases) simp_all

lemma bit_back [simp]:
  "bit_out code u (reverse_ticket l) t (bit_out code t l u b) = b"
  by (auto simp: bit_out_def reverse_flip)

lemma change_side:
  assumes "command l \<noteq> None"
  shows "bit_out code t (change_ticket m l) u b =
     bit_out code t l u (if code t=m then \<not>b else b)"
  using assms by (cases l rule: reverse_ticket.cases) (auto simp: bit_out_def change_bit_def)

lemma bit_commutes:
  "(if A then \<not> bit_out code t l u b else bit_out code t l u b) =
    bit_out code t l u (if A then \<not>b else b)"
  by (auto simp: bit_out_def)

locale rails =
  fixes E :: "'e set"
    and tone :: "'e \<Rightarrow> colour"
    and past :: "'e \<Rightarrow> letter list"
    and site :: "'e \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> 'x"
    and code :: "'e \<Rightarrow> nat \<Rightarrow> 'a::finite"
  assumes site_unique: "\<And>e f t u b c. e\<in>E \<Longrightarrow> f\<in>E \<Longrightarrow> tone e = tone f \<Longrightarrow>
      t\<le>length (past e) \<Longrightarrow> u\<le>length (past f) \<Longrightarrow> site e t b = site f u c \<Longrightarrow> e=f \<and> t=u \<and> b=c"
begin

abbreviation line where "line e \<equiv> reduced (past e)"
abbreviation to_slot where "to_slot e t l \<equiv> advance (line e) t (command l)"
abbreviation to_side where
  "to_side e t l b \<equiv> bit_out (code e) t l (to_slot e t l) b"

definition moves_to where
  "moves_to i (l::'a ticket) x y \<longleftrightarrow> (\<exists>e t b. e\<in>E \<and> tone e=i \<and> t\<le>length (past e) \<and>
    x=site e t b \<and> y=site e (to_slot e t l) (to_side e t l b))"

definition G where
  "G i l x = (if \<exists>y. moves_to i l x y then (THE y. moves_to i l x y) else x)"

lemma step_on:
  assumes e: "e\<in>E" and i: "tone e=i" and t: "t\<le>length (past e)"
  shows "G i l (site e t b) = site e (to_slot e t l) (to_side e t l b)"
proof -
  let ?P = "moves_to i l (site e t b)"
  let ?v = "site e (to_slot e t l) (to_side e t l b)"
  have good: "?P ?v" by (unfold moves_to_def, intro exI[of _ e] exI[of _ t] exI[of _ b]) (simp add: e i t)
  have only: "?P y \<Longrightarrow> y=?v" for y
  proof -
    assume "?P y"
    then obtain f u c where f: "f\<in>E" "tone f=i" "u\<le>length (past f)" "site e t b=site f u c"
        "y=site f (to_slot f u l) (to_side f u l c)" unfolding moves_to_def by auto
    have "e=f \<and> t=u \<and> b=c" by (rule site_unique[OF e f(1) _ t f(3,4)]) (simp add: i f)
    then show ?thesis by (simp add: f)
  qed
  have z: "\<exists>y. ?P y" by (rule exI[of _ ?v], rule good)
  show ?thesis by (simp only: G_def z if_True, rule the_equality, rule good, rule only, assumption)
qed

lemma on_or_idle:
  obtains "\<And>l. G i l x=x" | e t b where "e\<in>E" "tone e=i" "t\<le>length (past e)" "x=site e t b"
proof (cases "\<exists>l y. moves_to i l x y")
  case True
  then obtain e t b where h: "e\<in>E" "tone e=i" "t\<le>length (past e)" "x=site e t b"
    unfolding moves_to_def by auto
  show thesis by (rule that(2)[OF h])
next
  case False then show thesis by (intro that(1)) (simp add: G_def)
qed

lemma closed: "t\<le>length (past e) \<Longrightarrow> to_slot e t l \<le> length (past e)"
  by (intro advance_closed reduced_length)

lemma idle [simp]: "G i None x = x"
  by (cases rule: on_or_idle[where i=i and x=x]) (auto simp: step_on bit_out_def)

lemma undone: "G i (reverse_ticket l) (G i l x) = x"
proof (cases rule: on_or_idle[where i=i and x=x])
  assume "\<And>l. G i l x=x" then show ?thesis by simp
next
  fix e t b assume a: "e\<in>E" "tone e=i" "t\<le>length (past e)" "x=site e t b"
  show ?thesis by (simp only: a(4) step_on[OF a(1-3)] step_on[OF a(1,2) closed[OF a(3)]]
    reverse_command advance_back[OF reduced_clean] bit_back)
qed

lemma rail_instructions:
  "instructions (\<lambda>x l. G i l x) ticket_mass reverse_ticket None"
  by unfold_locales (simp_all add: undone ticket_nonneg ticket_one)

end

end
