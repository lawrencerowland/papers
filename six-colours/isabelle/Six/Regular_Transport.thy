theory Regular_Transport
  imports Regular_Mass
begin

section \<open>Each generator reflects one coordinate of the parameter\<close>

abbreviation standard_six :: "gm set" where
  "standard_six \<equiv> encoded ` six (local_bit (\<lambda>_. id)) across_face"

definition regular_gen :: "ax \<Rightarrow> bool \<Rightarrow> cell \<Rightarrow> cell" where
  "regular_gen i q = (if q then across_face i else local_bit (\<lambda>_. id) i)"

lemma classify_regular:
  assumes "g\<in>standard_six"
  obtains i q where "g=encoded (regular_gen i q)"
proof -
  consider (a) i where "g=encoded (across_face i)" | (b) i where "g=encoded (local_bit (\<lambda>_. id) i)"
    using assms by (auto simp: six_def)
  then show thesis
    by cases (rule that[where q=True], simp add: regular_gen_def, rule that[where q=False], simp add: regular_gen_def)
qed

lemma regular_back:
  "encoded (regular_gen i q) (encoded (regular_gen i q) x)=x"
  by (cases q) (simp_all add: encoded_def regular_gen_def local_involution across_involution)

definition reflect_r :: "ax \<Rightarrow> bool \<Rightarrow> grid \<Rightarrow> grid" where
  "reflect_r i q r = r(i:= (if q then 1 else 0) - r i)"

lemma reflect_back [simp]: "reflect_r i q (reflect_r i q r) = r"
  by (simp add: reflect_r_def)
lemma reflect_inj: "inj (reflect_r i q)"
  by (rule injI) (metis reflect_back)
lemma reflect_outer:
  assumes "r \<in> samples_box n"
  shows "reflect_r i q r \<in> samples_box (Suc n)"
proof (simp only: in_samples_box, rule allI)
  fix j
  have a: "abs (r j) \<le> int n" using assms by (simp add: in_samples_box)
  show "abs (reflect_r i q r j) \<le> int (Suc n)"
    using a by (cases "i=j", cases q) (simp_all add: reflect_r_def abs_le_iff)
qed

lemma reflected_component:
  "fst (regular_gen i q p) j - centre_bit (snd (regular_gen i q p) j) (reflect_r i q r j)
    = fst p j - centre_bit (snd p j) (r j)"
proof -
  obtain c b where p: "p=(c,b)" by (cases p)
  show ?thesis by (cases "j=i", cases q, cases "b i")
    (auto simp: p regular_gen_def code_stride reflect_r_def centre_bit_def)
qed

lemma reflected_cell:
  "contains_cell n (reflect_r i q r) (regular_gen i q p) \<longleftrightarrow> contains_cell n r p"
  by (simp only: contains_cell_def reflected_component)

lemma reflected_site:
  "encoded (regular_gen i q) x \<in> regular_set n (reflect_r i q r) \<longleftrightarrow> x\<in>regular_set n r"
  by (simp only: encoded_def regular_image reflected_cell regular_set_def mem_Collect_eq label_pack)

lemma transported:
  "encoded (regular_gen i q) ` regular_set n r = regular_set n (reflect_r i q r)"
proof (rule set_eqI, rule iffI)
  fix y assume "y\<in>encoded (regular_gen i q) ` regular_set n r"
  then show "y\<in>regular_set n (reflect_r i q r)" by (elim imageE) (simp add: reflected_site)
next
  fix y assume y: "y\<in>regular_set n (reflect_r i q r)"
  show "y\<in>encoded (regular_gen i q) ` regular_set n r"
    by (rule image_eqI[where x="encoded (regular_gen i q) y"])
       (simp add: regular_back, use reflected_site[of i q y n "reflect_r i q r"] y in simp)
qed

end
