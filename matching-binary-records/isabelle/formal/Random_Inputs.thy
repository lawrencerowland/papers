theory Random_Inputs
  imports Weyl_Metric
begin

section \<open>Product bits, recovery and translation\<close>

type_synonym seed = "nat \<times> place \<Rightarrow> bool"

definition flip_bits :: "(nat \<Rightarrow> place) \<Rightarrow> seed \<Rightarrow> seed" where
  "flip_bits e u j = (u j \<noteq> (snd j = e (fst j)))"

lemma flip_inverse [simp]: "flip_bits e (flip_bits e u) = u"
  by (rule ext) (unfold flip_bits_def, blast)

context coded
begin

definition raw :: "seed \<Rightarrow> nat \<Rightarrow> place set" where
  "raw u n = {i\<in>places F n. u (n,i)}"

definition sample :: "vertex \<Rightarrow> seed \<Rightarrow> signal" where
  "sample x u = encode x (raw u)"

definition slot_for :: "nat \<times> place \<Rightarrow> nat" where
  "slot_for j = (SOME k. W k = Some j)"

definition recover :: "signal \<Rightarrow> seed" where
  "recover s j = s (width_row,slot_for j)"

lemma raw_legal: "B.legal (raw u)"
  by (simp add: B.legal_def raw_def)

lemma flip_raw:
  assumes e: "\<And>n. e n \<in> places F n"
  shows "raw (flip_bits e u) = flip_at e (raw u)"
  by (rule ext) (use e in \<open>auto simp: raw_def flip_bits_def flip_at_def\<close>)

lemma slot_recovers:
  assumes i: "i \<in> places F n"
  shows "W (slot_for (n,i)) = Some (n,i)"
proof -
  have sub: "{i} \<subseteq> places F n" using i by simp
  have "\<exists>s. \<forall>j<card {i}. \<exists>t\<in>{i}. W (s+j) = Some (n,t)"
    by (rule B.blocks[unfolded contains_blocks_def, rule_format, OF _ sub]) simp
  then have "\<exists>k. W k = Some (n,i)" by simp
  then show ?thesis unfolding slot_for_def by (rule someI_ex)
qed

lemma restore: "raw (recover (sample x u)) = raw u"
proof (rule ext, rule set_eqI)
  fix n i
  show "(i \<in> raw (recover (sample x u)) n) = (i \<in> raw u n)"
  proof (cases "i \<in> places F n")
    case True
    show ?thesis using True by (simp add: raw_def recover_def sample_def placed_def slot_recovers[OF True], cases i, simp)
  next
    case False
    show ?thesis using False by (simp add: raw_def)
  qed
qed

lemma carrier: "sample x (recover (sample x u)) = sample x u"
  by (simp only: sample_def[of x "recover (sample x u)"] restore) (simp add: sample_def)

theorem input_lower: "d x y \<le> distortion (sample x u) (sample y v)"
  unfolding sample_def by (rule pointwise_lower[OF raw_legal raw_legal])

theorem input_optimum:
  fixes A :: "(nat \<times> place set) set"
  assumes f: "finite A"
  obtains e where "\<And>u. distortion (sample x u) (sample y (flip_bits e u)) = d x y"
     "\<And>u. B.record_bound x (raw u) y (raw (flip_bits e u)) A 0"
proof -
  obtain e where mem: "\<And>n. e n \<in> places F n"
    and opt: "B.optimal_flip x y A e"
    and eq: "\<And>U. B.legal U \<Longrightarrow> distortion (encode x U) (encode y (flip_at e U)) = d x y"
    by (rule pointwise_matching[where x=x and y=y, OF f]) (rule that, assumption+)
  show thesis
  proof (rule that[of e])
    show "\<And>u. distortion (sample x u) (sample y (flip_bits e u)) = d x y"
      unfolding sample_def flip_raw[OF mem] by (rule eq[OF raw_legal])
    show "\<And>u. B.record_bound x (raw u) y (raw (flip_bits e u)) A 0"
      unfolding flip_raw[OF mem] using opt raw_legal unfolding B.optimal_flip_def by blast
  qed
qed

end

theorem installed_code:
  assumes d: "unit_pseudometric d" and normal: "sublevel_trees d A"
  shows "\<exists>W. coded d (certificates A) W"
  using analytic_transport_code[OF d normal] unfolding coded_def by simp

end
