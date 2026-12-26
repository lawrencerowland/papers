theory Lattice_Moves
  imports Bounded_Motion
begin

section \<open>One instruction acts on every copy at the same time\<close>

definition assigned where
  "assigned i l z y \<longleftrightarrow> (\<exists>c x. valid x \<and> z=locate c x \<and> y=locate c (move i l x))"

definition lattice_move where
  "lattice_move i l z = (if \<exists>y. assigned i l z y then (THE y. assigned i l z y) else z)"

lemma move_on_copy:
  assumes x: "valid x"
  shows "lattice_move i l (locate c x) = locate c (move i l x)"
proof -
  let ?P = "assigned i l (locate c x)"
  let ?v = "locate c (move i l x)"
  have a: "?P ?v" unfolding assigned_def by (intro exI[of _ c] exI[of _ x]) (simp add: x)
  have valeq: "y=?v" if h: "?P y" for y
  proof -
    obtain d u where u: "valid u" "locate c x=locate d u" "y=locate d (move i l u)"
      using h unfolding assigned_def by auto
    then show ?thesis using locate_inj[OF x u(1,2)] by simp
  qed
  have t: "\<exists>y. ?P y" by (rule exI[of _ ?v], rule a)
  show ?thesis by (simp only: lattice_move_def t if_True, rule the_equality, rule a, rule valeq, assumption)
qed

lemma copy_or_fixed:
  obtains c x where "valid x" "z=locate c x" | "\<And>i l. lattice_move i l z=z"
proof (cases "\<exists>c x. valid x \<and> z=locate c x")
  case True then obtain c x where h: "valid x" "z=locate c x" by blast
  show thesis by (rule that(1)[OF h])
next
  case False
  have "\<not>(\<exists>y. assigned i l z y)" for i l
    using False unfolding assigned_def by auto
  then show ?thesis by (intro that(2)) (simp add: lattice_move_def)
qed

lemma lattice_undo:
  "lattice_move i (reverse_ticket l) (lattice_move i l z) = z"
proof (cases rule: copy_or_fixed[of z])
  fix c x assume h: "valid x" "z=locate c x"
  have v: "valid (move i l x)" using h(1) by (simp add: valid_image)
  show ?thesis by (simp only: h(2) move_on_copy[OF h(1)] move_on_copy[OF v] model.undone)
next
  assume "\<And>i l. lattice_move i l z=z" then show ?thesis by simp
qed

lemma lattice_bij: "bij (lattice_move i l)"
  by (rule bij_betw_byWitness[where f'="lattice_move i (reverse_ticket l)"])
     (simp_all add: lattice_undo, metis lattice_undo reverse_twice)

lemma lattice_bound: "box_step budget z (lattice_move i l z)"
  by (cases rule: copy_or_fixed[of z]) (simp_all add: move_on_copy located_move)

definition wobbling :: "(lattice \<Rightarrow> lattice) set" where
  "wobbling = {g. bij g \<and> (\<exists>r. \<forall>x. box_step r x (g x))}"

lemma wobbling_subfamily:
  "moves lattice_move \<subseteq> wobbling"
  by (auto simp: moves_def wobbling_def lattice_bij intro!: exI[of _ budget] lattice_bound)

end
