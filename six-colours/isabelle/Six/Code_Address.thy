theory Code_Address
  imports Code_Book
begin

section \<open>Recovering the matching at a start or midpoint\<close>

context codebook
begin

lemma on_lane: "central c \<Longrightarrow> lane i c"
  by (simp add: central_def lane_def)
lemma stride_lane: "lane i c \<Longrightarrow> lane i (stride i d c)"
  by (simp add: lane_def code_stride)
lemma center_ok: "central (center v)"
  by (simp add: central_def center_def mult.assoc[symmetric])
lemma midpoint_ok: "central (stride i M (center v))"
  by (auto simp: central_def code_stride center_def mult.assoc[symmetric])

lemma center_shift:
  "center (stride i d v) = stride i (d * (2*M)) (center v)"
  by (rule ext) (simp add: center_def code_stride distrib_right)

lemma center_inj: "inj center"
proof (rule injI)
  fix x y assume c: "center x=center y"
  show "x=y"
  proof (rule ext)
    fix j
    show "x j=y j" using fun_cong[OF c,of j] pos by (simp add: center_def)
  qed
qed

lemma decode_local:
  assumes z: "\<And>l. center v l \<le> c l" and h: "\<And>l. c l < center v l + 2*M"
  shows "decoded c=v"
proof (rule ext)
  fix l
  let ?r = "c l - center v l"
  have a: "?r div (2*M)=0" by (intro div_pos_pos_trivial) (use z[of l] h[of l] in linarith)+
  have "decoded c l = (?r + v l * (2*M)) div (2*M)" by (simp add: decoded_def center_def)
  also have "\<dots> = v l" by (subst div_mult_self1) (use pos a in auto)
  finally show "decoded c l=v l" .
qed

lemma reading_location:
  fixes v :: grid
  assumes u: "(i,U)\<in>L" and t: "d=0 \<or> d=M"
  defines "c \<equiv> stride (third_ax i) (int (slot i U)) (stride i d (center v))"
  shows "decoded c=v" and "c (third_ax i) mod M = int (slot i U)"
proof -
  have lt: "int (slot i U)<M" using bounds[OF u] by simp
  show "decoded c=v"
    by (rule decode_local) (use t lt in \<open>auto simp: c_def code_stride\<close>)
  have b: "int (slot i U) mod M = int (slot i U)" by (rule mod_pos_pos_trivial) (use lt in auto)
  show "c (third_ax i) mod M = int (slot i U)"
    by (simp add: c_def code_stride center_def mult.assoc[symmetric] add.commute b)
qed

lemma read_names:
  assumes u: "(i,U)\<in>L" and t: "d=0 \<or> d=M"
  shows "rename_at (stride (third_ax i) (int (slot i U)) (stride i d (center v))) =
    (if v\<in>U then exchange_names i else id)"
proof -
  let ?p = "stride i d (center v)"
  let ?c = "stride (third_ax i) (int (slot i U)) ?p"
  have p: "central ?p" using t by (auto simp only: center_ok midpoint_ok code_stride_zero)
  have l: "lane (third_ax i) ?c" by (intro stride_lane on_lane p)
  have r: "?c (third_ax i) mod M = int (slot i U)" by (rule reading_location(2)[OF u t])
  have b: "decoded ?c=v" by (rule reading_location(1)[OF u t])
  have test: "marked ?c i \<longleftrightarrow> v\<in>U"
  proof
    assume "marked ?c i"
    then obtain V where x: "(i,V)\<in>L" "slot i V=slot i U" "v\<in>V"
      by (auto simp: marked_def b r)
    have "(i,V)=(i,U)" by (rule inj_onD[OF unique x(2) x(1) u])
    then show "v\<in>U" using x(3) by simp
  next
    assume s: "v\<in>U"
    show "marked ?c i"
      unfolding marked_def
      by (intro conjI l, simp add: r bounds[OF u], rule exI[of _ U]) (simp add: u b r s)
  qed
  show ?thesis by (simp only: lane_unique[OF l] test)
qed

end

end
