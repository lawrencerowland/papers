theory Code_Switch
  imports Code_Steps
begin

section \<open>A word that consults one matching\<close>

definition dual_flip where
  "dual_flip i b = bit_flip i (bit_flip (next_ax i) b)"

lemma dual_back [simp]: "dual_flip i (dual_flip i b)=b"
  by (simp only: dual_flip_def, subst bit_flip_commute[where i="next_ax i" and j=i]) simp

definition signal :: "ax \<Rightarrow> bool \<Rightarrow> corners" where
  "signal i a = (if a then dual_flip i (\<lambda>_. False) else (\<lambda>_. False))"

lemma signal_read [simp]: "signal i a (third_ax i)=False"
  by (simp add: signal_def dual_flip_def)
lemma signal_direction [simp]: "signal i a i=a"
  by (simp add: signal_def dual_flip_def)
lemma signal_change [simp]: "dual_flip i (signal i a)=signal i (\<not>a)"
  by (cases a) (simp_all add: signal_def)

context codebook
begin

definition probe where
  "probe i r = wall i \<circ> (forth (third_ax i) ^^ r) \<circ> wall i \<circ> (retreat (third_ax i) ^^ r)"

definition inverse_probe where
  "inverse_probe i r = wall (next_ax i) \<circ> wall i \<circ> probe i r"

lemma probe_built: "probe i r\<in>built"
  unfolding probe_def by (intro comp_words wall_member forth_member retreat_member)
lemma inverse_probe_built: "inverse_probe i r\<in>built"
  unfolding inverse_probe_def by (intro comp_words wall_member probe_built)

lemma read_switch:
  assumes h: "central c" and z: "\<not>b (third_ax i)"
    and a: "rename_at (stride (third_ax i) (int r) c) = (if P then exchange_names i else id)"
  shows "probe i r (c,b) = (c, if P then dual_flip i b else b)"
proof -
  let ?k = "third_ax i"
  let ?d = "stride ?k (int r) c"
  have l: "lane ?k c" by (rule on_lane[OF h])
  have m: "lane ?k ?d" by (rule stride_lane[OF l])
  have y: "(retreat ?k ^^ r) (c,b) = (?d,b)" by (simp only: retreat_steps[OF l] z if_False)
  have x: "(forth ?k ^^ r) (?d,u) = (c,u)" if "\<not>u ?k" for u
    by (simp only: forth_steps[OF m] that if_False code_stride_add) simp
  show ?thesis
    by (cases P)
       (simp_all add: probe_def y a x z central_names[OF h] dual_flip_def)
qed

lemma read_probe:
  assumes u: "(i,U)\<in>L" and h: "c=center v \<or> c=stride i M (center v)"
  shows "probe i (slot i U) (c,signal i a) = (c,signal i (a \<noteq> (v\<in>U)))"
proof -
  have ok: "central c" using h by (auto simp: center_ok midpoint_ok)
  obtain d where d: "d=0 \<or> d=M" "c=stride i d (center v)"
    using h by (elim disjE) (rule that[of 0], simp, simp, rule that[of M], simp, simp)
  have names: "rename_at (stride (third_ax i) (int (slot i U)) c) =
       (if v\<in>U then exchange_names i else id)"
    by (simp only: d(2) read_names[OF u d(1)])
  show ?thesis by (subst read_switch[OF ok _ names]) (auto simp: signal_change)
qed

lemma read_complement:
  assumes u: "(i,U)\<in>L" and h: "c=center v \<or> c=stride i M (center v)"
  shows "inverse_probe i (slot i U) (c,signal i a) = (c,signal i (a = (v\<in>U)))"
proof -
  have ok: "central c" using h by (auto simp: center_ok midpoint_ok)
  have b: "bit_flip (next_ax i) (bit_flip i u) = dual_flip i u" for u
    by (simp only: dual_flip_def bit_flip_commute[where i="next_ax i" and j=i])
  show ?thesis by (simp add: inverse_probe_def read_probe[OF u h] central_names[OF ok] b)
qed

end

end
