theory Code_Travel
  imports Code_Switch
begin

section \<open>A passage to the midpoint and back to a represented vertex\<close>

context codebook
begin

definition mid :: "ax \<Rightarrow> grid \<Rightarrow> grid" where
  "mid i v = stride i M (center v)"

abbreviation at_start where "at_start i v a \<equiv> (center v,signal i a)"
abbreviation at_mid where "at_mid i v a \<equiv> (mid i v,signal i a)"

lemma forward_first:
  "(forth i ^^ m) (at_start i v True) = at_mid i v True"
  by (simp only: forth_steps[OF on_lane[OF center_ok]] signal_direction mid_def if_True)

lemma backward_first:
  "(forth i ^^ m) (at_start i v False) = at_mid i (stride i (-1) v) False"
  by (simp only: forth_steps[OF on_lane[OF center_ok]] signal_direction mid_def if_False
       center_shift code_stride_add) (simp add: algebra_simps)

lemma forward_second:
  "(forth i ^^ m) (at_mid i v True) = at_start i (stride i 1 v) True"
  by (simp only: mid_def forth_steps[OF on_lane[OF midpoint_ok]] signal_direction if_True
       center_shift code_stride_add) (simp add: algebra_simps)

lemma backward_second:
  "(forth i ^^ m) (at_mid i v False) = at_start i v False"
  by (simp only: mid_def forth_steps[OF on_lane[OF midpoint_ok]] signal_direction if_False
       code_stride_add) simp

lemma switch_start:
  assumes u: "(i,U)\<in>L"
  shows "probe i (slot i U) (at_start i v False) = at_start i v (v\<in>U)"
    "inverse_probe i (slot i U) (at_start i v a) = at_start i v (a = (v\<in>U))"
    "inverse_probe i (slot i U) (at_mid i v a) = at_mid i v (a = (v\<in>U))"
proof -
  have c: "center v=center v \<or> center v=stride i M (center v)" by simp
  have t: "mid i v=center v \<or> mid i v=stride i M (center v)" by (simp add: mid_def)
  show "probe i (slot i U) (at_start i v False) = at_start i v (v\<in>U)"
    by (simp only: read_probe[OF u c]) simp
  show "inverse_probe i (slot i U) (at_start i v a) = at_start i v (a = (v\<in>U))"
    by (rule read_complement[OF u c])
  show "inverse_probe i (slot i U) (at_mid i v a) = at_mid i v (a = (v\<in>U))"
    by (rule read_complement[OF u t])
qed

definition trip :: "ax \<Rightarrow> nat \<Rightarrow> cell \<Rightarrow> cell" where
  "trip i r = inverse_probe i r \<circ> (forth i ^^ m) \<circ> inverse_probe i r \<circ> (forth i ^^ m) \<circ> probe i r"

lemma trip_built: "trip i r\<in>built"
  unfolding trip_def by (intro comp_words inverse_probe_built forth_member probe_built)

definition represent :: "grid \<Rightarrow> cell" where
  "represent v = (center v,\<lambda>_. False)"

lemma represent_inj: "inj represent"
  by (rule injI, rule injD[OF center_inj]) (simp add: represent_def)

lemma info_zero: "represent v = at_start i v False" by (simp add: represent_def signal_def)

lemma active_trip:
  assumes u: "(i,U)\<in>L" and a: "v\<in>U"
  shows "trip i (slot i U) (represent v) = represent (stride i 1 v)"
proof -
  have b: "stride i 1 v\<notin>U" using good u a by (auto simp: family_def spaced_def)
  show ?thesis
    by (simp only: trip_def comp_apply info_zero[of _ i] switch_start[OF u] a b
        forward_first forward_second simp_thms)
qed

end

end
