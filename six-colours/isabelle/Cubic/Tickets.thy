theory Tickets
  imports Rail_Steps
begin

section \<open>Uniform switches before and after an involution\<close>

type_synonym 'a switches = "'a \<Rightarrow> bool"
type_synonym 'a ticket = "(turn \<times> 'a switches \<times> 'a switches) option"
type_synonym 'a script = "(colour \<Rightarrow> 'a ticket) list"
type_synonym directions = "colour \<Rightarrow> letter"

lemma card_fun_space:
  "card (UNIV::('i::finite \<Rightarrow> 'a::finite) set) =
    card (UNIV::'a set) ^ card (UNIV::'i set)"
proof -
  have "PiE (UNIV::'i set) (\<lambda>_. UNIV::'a set) = UNIV"
    by (auto simp: PiE_def Pi_def extensional_def)
  then show ?thesis using card_PiE[of "UNIV::'i set" "\<lambda>_. UNIV::'a set"] by simp
qed

lemma card_pair_space:
  "card (UNIV::('a\<times>'b) set) = card (UNIV::'a set) * card (UNIV::'b set)"
  using card_cartesian_product[of "UNIV::'a set" "UNIV::'b set"] by simp

lemma card_option_space:
  "card (UNIV::('a::finite option) set) = Suc (card (UNIV::'a set))"
  by (subst UNIV_option_conv) (simp add: card_image inj_def)

lemma card_turn [simp]: "card (UNIV::turn set) = 3"
  by (simp add: card_option_space)
lemma card_letter [simp]: "card (UNIV::letter set) = 4"
  by (simp add: card_option_space)
lemma card_colour [simp]: "card (UNIV::colour set) = 4"
  by (simp add: card_pair_space)
lemma card_directions [simp]: "card (UNIV::directions set) = 256"
  by (simp add: card_fun_space)

lemma sum_option_space:
  fixes f :: "'a::finite option \<Rightarrow> real"
  shows "(\<Sum>x\<in>UNIV. f x) = f None + (\<Sum>x\<in>UNIV. f (Some x))"
  by (subst UNIV_option_conv, subst sum.insert)
     (auto simp: sum.reindex inj_def o_def)

lemma sum_turn:
  fixes f :: "turn \<Rightarrow> real"
  shows "(\<Sum>x\<in>UNIV. f x) = f None + (f (Some False) + f (Some True))"
  by (subst sum_option_space, subst UNIV_bool) simp

lemma sum_pair_space:
  fixes f :: "'a\<times>'b \<Rightarrow> real"
  shows "(\<Sum>x\<in>UNIV. f x) = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. f (a,b))"
  using sum.cartesian_product'[of f UNIV UNIV] by simp

fun command :: "'a ticket \<Rightarrow> letter" where
  "command None = None"
| "command (Some (j,b,c)) = Some j"

fun reverse_ticket :: "'a ticket \<Rightarrow> 'a ticket" where
  "reverse_ticket None = None"
| "reverse_ticket (Some (j,b,c)) = Some (j,c,b)"

fun ticket_mass :: "'a::finite ticket \<Rightarrow> real" where
  "ticket_mass None = 1/2"
| "ticket_mass (Some (j,b,c)) =
     1 / (6 * real (card (UNIV :: 'a switches set)) * real (card (UNIV :: 'a switches set)))"

lemma ticket_nonneg: "0 \<le> ticket_mass l"
  by (cases l rule: ticket_mass.cases) simp_all

lemma reverse_mass [simp]: "ticket_mass (reverse_ticket l) = ticket_mass l"
  by (cases l rule: ticket_mass.cases) simp_all

lemma reverse_twice [simp]: "reverse_ticket (reverse_ticket l) = l"
  by (cases l rule: reverse_ticket.cases) simp_all

lemma ticket_average:
  fixes f :: "letter \<Rightarrow> real"
  shows "(\<Sum>l\<in>(UNIV::'a::finite ticket set). ticket_mass l * f (command l)) =
    (1/2) * f None + (1/6) * (\<Sum>j\<in>UNIV. f (Some j))"
proof -
  have nn: "real (card (UNIV::'a switches set)) \<noteq> 0" by simp
  show ?thesis
    by (subst sum_option_space, subst sum_pair_space,
        subst sum_pair_space, simp only: ticket_mass.simps command.simps sum_constant
          sum_distrib_left of_nat_id, rule arg_cong[where f="\<lambda>z. 1/2 * f None + z"],
        rule sum.cong[OF refl]) (simp add: field_simps nn)
qed

lemma ticket_one: "(\<Sum>l\<in>(UNIV::'a::finite ticket set). ticket_mass l) = 1"
  using ticket_average[of "\<lambda>_. 1", where 'a='a] by simp

end
