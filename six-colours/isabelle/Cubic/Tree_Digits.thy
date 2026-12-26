theory Tree_Digits
  imports Route_Estimate
begin

section \<open>A tree digit consists of four movement letters and a free choice\<close>

type_synonym extra = "(turn \<times> bool \<times> bool) \<Rightarrow> bool"
type_synonym digit = "directions \<times> extra"
type_synonym node = "digit list"
type_synonym symbol = "extra \<Rightarrow> bool"

lemma card_extra: "card (UNIV::extra set) = routes"
  by (simp add: routes_def card_fun_space card_pair_space)

lemma card_digit: "card (UNIV::digit set) = degreeN"
  by (simp only: card_pair_space card_extra card_directions) (simp add: routes_def degreeN_def)

lemma card_symbol: "card (UNIV::symbol set) = 2^4096"
  by (subst card_fun_space) (simp only: card_extra routes_def card_UNIV_bool)

definition port :: "digit \<Rightarrow> nat" where
  "port = (SOME f. bij_betw f UNIV {..<degreeN})"

lemma port_bij: "bij_betw port UNIV {..<degreeN}"
  unfolding port_def by (rule someI_ex[where P="\<lambda>f::digit\<Rightarrow>nat. bij_betw f UNIV {..<degreeN}"], rule finite_same_card_bij) (simp_all add: card_digit)

lemma port_bound [simp]: "port d < degreeN"
  using bspec[OF bij_betwE[OF port_bij] UNIV_I, of d] by simp

lemma port_inj [simp]: "port d=port e \<longleftrightarrow> d=e"
  by (rule inj_eq[OF bij_betw_imp_inj_on[OF port_bij]])

lemma port_inv [simp]: "j<degreeN \<Longrightarrow> port (inv port j) = j"
  by (rule bij_betw_inv_into_right[OF port_bij]) simp

lemma inv_port [simp]: "inv port (port d) = d"
  by (rule bij_betw_inv_into_left[OF port_bij UNIV_I])

lemma real_extra [simp]: "real (card (UNIV::extra set)) = real routes"
  by (simp only: card_extra)

lemma extra_nonzero: "real routes \<noteq> 0" using routes_pos by simp

lemma card_branches: "real (card (wordsN n::extra list set)) = widthN n"
  by (simp add: widthN_def card_extra)

end
