theory Regular_Bound
  imports Regular_Transport
begin

section \<open>Only the boundary of the box of parameters can contribute to the error\<close>

definition shell_r :: "nat \<Rightarrow> grid set" where
  "shell_r n = samples_box (Suc n) - samples_box n"

lemma finite_shell [simp]: "finite (shell_r n)" by (simp add: shell_r_def)

lemma lift_event:
  "reflect_r i q ` event_r n A \<subseteq> event_r n (image (encoded (regular_gen i q)) ` A) \<union> shell_r n"
proof
  fix y assume "y\<in>reflect_r i q ` event_r n A"
  then obtain r where r: "r\<in>samples_box n" "regular_set n r\<in>A" "y=reflect_r i q r"
    by (auto simp: event_r_def)
  have b: "y\<in>samples_box (Suc n)" by (simp only: r(3) reflect_outer[OF r(1)])
  have e: "regular_set n y \<in> image (encoded (regular_gen i q)) ` A"
    by (rule image_eqI[OF _ r(2)]) (simp only: transported r(3))
  show "y \<in> event_r n (image (encoded (regular_gen i q)) ` A) \<union> shell_r n"
    using b e by (auto simp: event_r_def shell_r_def)
qed

lemma cardinal_loss:
  assumes g: "g\<in>standard_six"
  shows "card (event_r n A) \<le> card (event_r n (image g ` A)) + card (shell_r n)"
proof -
  obtain i q where e: "g=encoded (regular_gen i q)" by (rule classify_regular[OF g], rule that, assumption)
  have "card (event_r n A) = card (reflect_r i q ` event_r n A)"
    by (rule card_image[symmetric]) (rule inj_on_subset[OF reflect_inj], simp)
  also have "\<dots> \<le> card (event_r n (image g ` A) \<union> shell_r n)"
    by (rule card_mono) (simp, simp only: e lift_event)
  also have "\<dots> \<le> card (event_r n (image g ` A)) + card (shell_r n)" by (rule card_Un_le)
  finally show ?thesis .
qed

lemma twice_regular_event:
  assumes g: "g\<in>standard_six"
  shows "image g ` image g ` A = A"
proof -
  obtain i q where e: "g=encoded (regular_gen i q)" by (rule classify_regular[OF g], rule that, assumption)
  show ?thesis by (simp add: e image_image regular_back)
qed

definition shell_fraction :: "nat \<Rightarrow> real" where
  "shell_fraction n = real (card (shell_r n)) / real (card (samples_box n))"

lemma mass_loss:
  assumes g: "g\<in>standard_six"
  shows "regular_mass n A - regular_mass n (image g ` A) \<le> shell_fraction n"
proof -
  have c: "real (card (event_r n A)) - real (card (event_r n (image g ` A))) \<le> real (card (shell_r n))"
    using of_nat_mono[OF cardinal_loss[OF g, of n A], where 'a=real] by simp
  show ?thesis by (simp only: regular_mass_def shell_fraction_def diff_divide_distrib[symmetric],
    rule divide_right_mono[OF c]) simp
qed

lemma regular_deviation:
  assumes g: "g\<in>standard_six"
  shows "abs (regular_mass n (image g ` A) - regular_mass n A) \<le> shell_fraction n"
  using mass_loss[OF g, of n A] mass_loss[OF g, of n "image g ` A"]
  by (simp add: twice_regular_event[OF g] abs_le_iff)

end
