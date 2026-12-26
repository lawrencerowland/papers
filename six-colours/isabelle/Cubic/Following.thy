theory Following
  imports Rail_Permutations
begin

section \<open>Following the switched pair\<close>

context rails
begin

abbreviation trace_point where
  "trace_point i x w \<equiv> arrival (\<lambda>x l. G i l x) x (component i w)"

lemma trace_toggle:
  fixes w :: "'a script"
  assumes e: "e\<in>E" and i: "tone e=i"
    and t: "t \<le> length (past e)"
    and at: "h < length w"
    and moving: "component i (trajectory w) ! h \<noteq> None"
    and slot: "arrival (advance (line e)) t (take h (component i (trajectory w))) = k"
  shows "trace_point i (site e t b) (toggle h i m w) =
      trace_point i (site e t (if code e k = m then \<not>b else b)) w"
  using t at moving slot
proof (induction h arbitrary: t b w)
  case 0
  then obtain a v where av: "w=a#v" by (cases w) auto
  have kt: "k=t" using 0(4) by simp
  have cmd: "command (a i) \<noteq> None" using 0(3) by (simp add: av)
  show ?case
    by (simp only: av kt toggle.simps component_simps row_changed arrival.simps
        step_on[OF e i 0(1)] change_command change_side[OF cmd])
next
  case (Suc h)
  then obtain a v where av: "w=a#v" by (cases w) auto
  let ?u = "to_slot e t (a i)"
  let ?b = "to_side e t (a i) b"
  have nx: "?u \<le> length (past e)" by (rule closed[OF Suc.prems(1)])
  have at: "h < length v" using Suc.prems(2) by (simp add: av)
  have mov: "component i (trajectory v) ! h \<noteq> None" using Suc.prems(3) by (simp add: av)
  have pos: "arrival (advance (line e)) ?u (take h (component i (trajectory v))) = k"
    using Suc.prems(4) by (simp add: av)
  note ih = Suc.IH[OF nx at mov pos]
  show ?case
    by (simp only: av toggle.simps component_simps arrival.simps step_on[OF e i Suc.prems(1)]
        ih bit_commutes)
qed

lemma trace_image:
  "endpoint (images G) i w S = (\<lambda>x. trace_point i x w) ` S"
proof -
  have "arrival (images G i) S v = (\<lambda>x. arrival (\<lambda>x l. G i l x) x v) ` S" for v S
    by (induction v arbitrary: S) (simp_all add: images_def image_image)
  then show ?thesis unfolding endpoint_def by simp
qed

lemma pull_member:
  "x \<in> inv (endpoint (images G) i w) F \<longleftrightarrow> trace_point i x w \<in> F"
proof -
  interpret V: instructions "images G i" ticket_mass reverse_ticket None
    by (rule images_instructions, rule rail_instructions)
  interpret P: instructions "\<lambda>x l. G i l x" ticket_mass reverse_ticket None
    by (rule rail_instructions)
  let ?h = "endpoint (images G) i w"
  have v: "bij ?h" unfolding endpoint_def[abs_def] by (rule V.arrival_bij)
  have p: "inj (\<lambda>x. trace_point i x w)" by (rule bij_is_inj[OF P.arrival_bij])
  have eq: "(\<lambda>x. trace_point i x w) ` inv ?h F = F"
    by (simp only: trace_image[symmetric] surj_f_inv_f[OF bij_is_surj[OF v]])
  have "trace_point i x w \<in> F \<longleftrightarrow> trace_point i x w \<in> (\<lambda>x. trace_point i x w) ` inv ?h F"
    by (simp only: eq)
  also have "\<dots> \<longleftrightarrow> x\<in>inv ?h F" using inj_image_mem_iff[OF p, of x "inv ?h F"] by simp
  finally show ?thesis by simp
qed

end

end
