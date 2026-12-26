theory Edge_Codes
  imports Comb
begin

section \<open>Distinct switch instructions on each stage\<close>

definition layer :: "nat \<Rightarrow> link set" where
  "layer n = (wordsN n \<times> {..<degreeN} \<times> {..<height n}) \<times> UNIV"

lemma layer_finite [simp]: "finite (layer n)" by (simp add: layer_def)

lemma layer_index:
  "e\<in>E \<Longrightarrow> length (source e)=n \<Longrightarrow> e\<in>layer n"
  by (cases e) (auto simp: layer_def source_def)

lemma layer_size:
  "card (layer n) = 2^(31*n+32)"
proof -
  have B: "degreeN = 2^20" by (simp add: degreeN_def)
  have L: "height n = 2^(11 * Suc n)"
  proof -
    have "2048 = (2::nat)^11" by simp
    then show ?thesis by (simp only: height_def power_mult)
  qed
  have "card (layer n) = (degreeN^n * (degreeN * height n)) * 2"
    by (simp add: layer_def card_digit card_cartesian_product)
  also have "\<dots> = ((2::nat)^(20*n) * (2^20 * 2^(11*Suc n))) * 2^1"
    by (simp only: B L power_mult power_one_right)
  also have "\<dots> = 2^(31*n+32)"
    by (simp only: power_add[symmetric], rule arg_cong[where f="\<lambda>j. (2::nat)^j"]) simp
  finally show ?thesis .
qed

lemma code_capacity:
  assumes "128 \<le> n"
  shows "card (layer n) \<le> card (wordsN (cells n)::symbol list set)"
proof -
  have t: "n mod 64 < 64" by simp
  have a: "n div 64 * 64 + n mod 64 = n" by (rule div_mult_mod_eq)
  have e: "31*n + 32 \<le> 4096 * cells n"
    unfolding cells_def using a t assms by linarith
  show ?thesis by (simp only: layer_size wordsN_card card_symbol power_mult[symmetric],
      rule power_increasing[OF e]) simp
qed

definition assign :: "nat \<Rightarrow> link \<Rightarrow> symbol list" where
  "assign n = (SOME f. f ` layer n \<subseteq> wordsN (cells n) \<and> inj_on f (layer n))"

lemma assignment:
  assumes n: "128\<le>n"
  shows "assign n ` layer n \<subseteq> wordsN (cells n) \<and> inj_on (assign n) (layer n)"
  unfolding assign_def
  by (rule someI_ex[where P="\<lambda>f::link\<Rightarrow>symbol list. f ` layer n \<subseteq> wordsN (cells n) \<and> inj_on f (layer n)"],
      rule card_le_inj[OF layer_finite wordsN_finite code_capacity[OF n]])

definition serial :: "link \<Rightarrow> nat \<Rightarrow> symbol" where
  "serial e k = assign (length (source e)) e ! k"

lemma serial_distinct:
  assumes n: "128\<le>n" and e: "e\<in>E" "length (source e)=n"
    and f: "f\<in>E" "length (source f)=n" and ne: "e\<noteq>f"
  shows "\<exists>k<cells n. serial e k\<noteq>serial f k"
proof -
  have L: "e\<in>layer n" "f\<in>layer n" by (rule layer_index[OF e], rule layer_index[OF f])
  from assignment[OF n] have sz: "length (assign n z) = cells n" if "z\<in>layer n" for z
    using that by (auto dest: subsetD)
  have diff: "assign n e \<noteq> assign n f"
    using inj_onD[OF conjunct2[OF assignment[OF n]] _ L] ne by auto
  show ?thesis
  proof (rule ccontr)
    assume "\<not> (\<exists>k<cells n. serial e k\<noteq>serial f k)"
    then have "assign n e = assign n f"
      by (intro nth_equalityI) (auto simp: sz[OF L(1)] sz[OF L(2)] serial_def e(2) f(2))
    then show False using diff by simp
  qed
qed

end
