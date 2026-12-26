theory Regular_Boxes
  imports Grid_Words Code_Grid
begin

section \<open>An explicit family of finite laws for the periodic colouring\<close>

definition samples_box :: "nat \<Rightarrow> grid set" where
  "samples_box n = PiE UNIV (\<lambda>_. {-int n..int n})"

lemma in_samples_box [simp]:
  "x\<in>samples_box n \<longleftrightarrow> (\<forall>i. abs (x i) \<le> int n)"
  by (simp add: samples_box_def PiE_def Pi_def extensional_def abs_le_iff, rule iffI, intro allI, rename_tac k, drule_tac x=k in spec, linarith, intro allI, rename_tac k, drule_tac x=k in spec, linarith)

lemma finite_samples_box [simp]: "finite (samples_box n)"
  unfolding samples_box_def by (intro finite_PiE) simp_all

lemma size_samples_box [simp]: "card (samples_box n) = (2*n+1)^3"
proof -
  have a: "nat (int n - - int n + 1)=2*n+1"
    by (subst nat_eq_iff) (simp_all add: algebra_simps)
  show ?thesis by (simp only: samples_box_def card_PiE[OF finite] card_atLeastAtMost_int
     prod_constant label_grid_size a)
qed

lemma samples_box_monotone: "samples_box n \<subseteq> samples_box (Suc n)"
  by (auto, drule_tac x=i in spec, linarith)

definition centre_bit :: "bool \<Rightarrow> int \<Rightarrow> int" where
  "centre_bit b r = (if b then -r else r)"

definition contains_cell :: "nat \<Rightarrow> grid \<Rightarrow> cell \<Rightarrow> bool" where
  "contains_cell n r p \<longleftrightarrow> (\<forall>i. abs (fst p i - centre_bit (snd p i) (r i)) \<le> 2 * int n)"

definition regular_set :: "nat \<Rightarrow> grid \<Rightarrow> grid set" where
  "regular_set n r = {x. contains_cell n r (pack_cell x)}"

lemma regular_image [simp]: "unpack_cell p\<in>regular_set n r \<longleftrightarrow> contains_cell n r p"
  by (simp add: regular_set_def)

lemma regular_small:
  assumes a: "r\<in>samples_box n"
  shows "finite (regular_set n r)"
proof -
  have b: "regular_set n r \<subseteq> unpack_cell ` (samples_box (3*n) \<times> UNIV)"
  proof
    fix x assume x: "x\<in>regular_set n r"
    have cx: "fst (pack_cell x)\<in>samples_box (3*n)"
    proof (simp only: in_samples_box, rule allI)
      fix j
      have r: "abs (r j) \<le> int n" using a by simp
      have g: "abs (fst (pack_cell x) j - centre_bit (snd (pack_cell x) j) (r j)) \<le> 2 * int n"
        using x by (auto simp: regular_set_def contains_cell_def)
      show "abs (fst (pack_cell x) j) \<le> int (3*n)"
        using r g by (cases "snd (pack_cell x) j") (simp_all only: centre_bit_def if_True if_False
           abs_le_iff of_nat_mult of_nat_numeral, linarith+)
    qed
    show "x\<in>unpack_cell ` (samples_box (3*n) \<times> UNIV)"
      by (rule image_eqI[where x="pack_cell x"]) (use cx in \<open>simp_all add: mem_Times_iff\<close>)
  qed
  show ?thesis by (rule finite_subset[OF b]) simp
qed

end
