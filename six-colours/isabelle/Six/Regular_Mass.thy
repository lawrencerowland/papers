theory Regular_Mass
  imports Regular_Boxes
begin

declare in_samples_box[simp del]

definition event_r :: "nat \<Rightarrow> grid set set \<Rightarrow> grid set" where
  "event_r n A = {r\<in>samples_box n. regular_set n r\<in>A}"

definition regular_mass :: "nat \<Rightarrow> grid set set \<Rightarrow> real" where
  "regular_mass n A = real (card (event_r n A)) / real (card (samples_box n))"

lemma finite_event [simp]: "finite (event_r n A)" by (simp add: event_r_def)
lemma event_full: "event_r n Pfin = samples_box n"
  by (auto simp: event_r_def regular_small)
lemma mass_full: "event_r n A = samples_box n \<Longrightarrow> regular_mass n A = 1"
  by (simp add: regular_mass_def)

lemma regular_prob: "finite_mass Pfin (regular_mass n)"
proof
  show "regular_mass n Pfin=1" by (rule mass_full[OF event_full])
  show "0 \<le> regular_mass n B" if "B\<subseteq>Pfin" for B by (simp add: regular_mass_def)
  show "regular_mass n (B\<union>C)=regular_mass n B + regular_mass n C"
    if d: "B\<subseteq>Pfin" "C\<subseteq>Pfin" "B\<inter>C={}" for B C
  proof -
    have u: "event_r n (B\<union>C) = event_r n B \<union> event_r n C" by (auto simp: event_r_def)
    have z: "event_r n B \<inter> event_r n C = {}" using d(3) by (auto simp: event_r_def)
    show ?thesis by (simp only: regular_mass_def u card_Un_disjoint[OF finite_event finite_event z]
       of_nat_add add_divide_distrib)
  qed
qed

lemma sample_absorbs:
  assumes b: "fst (pack_cell x) \<in> samples_box n" and z: "r\<in>samples_box n"
  shows "x\<in>regular_set n r"
proof (simp only: regular_set_def mem_Collect_eq contains_cell_def, rule allI)
  fix j
  have a: "abs (fst (pack_cell x) j) \<le> int n" "abs (r j) \<le> int n" using b z by (auto simp: in_samples_box)
  show "abs (fst (pack_cell x) j - centre_bit (snd (pack_cell x) j) (r j)) \<le> 2 * int n"
    using a by (cases "snd (pack_cell x) j") (simp_all only: centre_bit_def if_True if_False abs_le_iff, linarith+)
qed

lemma eventually_sample_box:
  "eventually (\<lambda>n. x\<in>samples_box n) sequentially"
proof (simp only: in_samples_box, rule eventually_all_finite)
  fix i
  show "eventually (\<lambda>n. abs (x i) \<le> int n) sequentially"
    by (rule eventually_sequentiallyI[where c="nat (abs (x i))"]) simp
qed

lemma regular_cones:
  assumes k: "finite K"
  shows "eventually (\<lambda>n. regular_mass n (cone K)=1) sequentially"
proof -
  have e: "eventually (\<lambda>n. \<forall>x\<in>K. fst (pack_cell x)\<in>samples_box n) sequentially"
    by (intro eventually_ball_finite[OF k] ballI eventually_sample_box)
  show ?thesis
  proof (rule eventually_mono[OF e], rule mass_full)
    fix n
    assume a: "\<forall>x\<in>K. fst (pack_cell x)\<in>samples_box n"
    show "event_r n (cone K) = samples_box n"
      using a by (auto simp: event_r_def regular_small intro: sample_absorbs)
  qed
qed

end
