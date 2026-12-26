theory Code_Grid
  imports Six_Base
begin

section \<open>Coordinate moves and the unmodified colouring\<close>

abbreviation third_ax :: "ax \<Rightarrow> ax" where
 "third_ax i \<equiv> next_ax (next_ax i)"

lemma code_next [simp]: "next_ax i \<noteq> i" "i \<noteq> next_ax i" "third_ax i \<noteq> i" "i \<noteq> third_ax i"
  "next_ax (third_ax i) = i" "third_ax i \<noteq> next_ax i" "next_ax i \<noteq> third_ax i"
  by (cases i, simp_all)+

lemma code_third_inj: "third_ax i = third_ax j \<Longrightarrow> i=j"
  by (metis code_next(5))

lemma code_stride: "stride i d c t = (if t=i then c t+d else c t)"
  by (simp add: stride_def)

lemma code_stride_zero [simp]: "stride i 0 c = c" by (simp add: stride_def)

lemma code_stride_add: "stride i d (stride i s c) = stride i (s+d) c"
  by (simp add: stride_def add.assoc)

type_synonym corners = "ax \<Rightarrow> bool"
definition bit_flip :: "ax \<Rightarrow> corners \<Rightarrow> corners" where
  "bit_flip i b = b(i:=\<not>b i)"

lemma bit_flip_at [simp]: "bit_flip i b i = (\<not>b i)" by (simp add: bit_flip_def)
lemma bit_flip_away [simp]: "l\<noteq>i \<Longrightarrow> bit_flip i b l=b l" by (simp add: bit_flip_def)
lemma bit_flip_back [simp]: "bit_flip i (bit_flip i b)=b" by (simp add: bit_flip_def)
lemma bit_flip_commute: "bit_flip i (bit_flip j b) = bit_flip j (bit_flip i b)"
  by (cases "i=j") (simp_all add: bit_flip_def fun_upd_twist)

definition local_bit :: "(grid \<Rightarrow> ax \<Rightarrow> ax) \<Rightarrow> ax \<Rightarrow> cell \<Rightarrow> cell" where
  "local_bit f i p = (fst p, bit_flip (f (fst p) i) (snd p))"

definition across_face :: "ax \<Rightarrow> cell \<Rightarrow> cell" where
  "across_face i p = (stride i (if snd p i then 1 else -1) (fst p), bit_flip i (snd p))"

lemma local_bit_pair [simp]: "local_bit f i (c,b) = (c, bit_flip (f c i) b)"
  by (simp add: local_bit_def)
lemma across_pair [simp]: "across_face i (c,b) = (stride i (if b i then 1 else -1) c, bit_flip i b)"
  by (simp add: across_face_def)

lemma local_involution: "local_bit f i (local_bit f i p) = p"
  by (cases p) simp
lemma across_involution: "across_face i (across_face i p) = p"
  by (cases p) (simp add: code_stride_add)

lemma local_unpack:
  assumes a: "f c t = i"
  shows "unpack_cell (local_bit f t (c,b)) = stride i (if b i then -1 else 1) (unpack_cell (c,b))"
  by (rule ext, rename_tac l, case_tac "l=i") (auto simp: unpack_cell_def a code_stride)

lemma across_unpack:
  "unpack_cell (across_face i (c,b)) = stride i (if b i then 1 else -1) (unpack_cell (c,b))"
  by (rule ext, rename_tac l, case_tac "l=i") (auto simp: unpack_cell_def code_stride)

lemma local_in_six: "local_bit f i \<in> six (local_bit f) across_face"
  by (auto simp: six_def)
lemma across_in_six: "across_face i \<in> six (local_bit f) across_face"
  by (auto simp: six_def)

lemma local_edges:
  assumes s: "\<And>c. surj (f c)"
  shows "(\<lambda>g. unpack_cell (g (c,b))) ` six (local_bit f) across_face = neighbours (unpack_cell (c,b))"
proof (rule set_eqI, rule iffI)
  fix y
  assume "y\<in>(\<lambda>g. unpack_cell (g (c,b))) ` six (local_bit f) across_face"
  then obtain g where g: "g\<in>six (local_bit f) across_face" "y=unpack_cell (g (c,b))" by blast
  consider (a) i where "g=local_bit f i" | (d) i where "g=across_face i"
    using g(1) unfolding six_def by auto
  then show "y\<in>neighbours (unpack_cell (c,b))"
  proof cases
    case (a i)
    have e: "y=stride (f c i) (if b (f c i) then -1 else 1) (unpack_cell (c,b))"
      by (simp only: g(2) a local_unpack[OF refl])
    show ?thesis unfolding neighbours_def
      by (rule CollectI, rule exI[of _ "f c i"], rule exI[of _ "if b (f c i) then -1 else 1"]) (auto simp only: e split: if_splits)
  next
    case (d i)
    show ?thesis unfolding neighbours_def
      by (rule CollectI, rule exI[of _ i], rule exI[of _ "if b i then 1 else -1"]) (auto simp only: g(2) d across_unpack split: if_splits)
  qed
next
  fix y assume "y\<in>neighbours (unpack_cell (c,b))"
  then obtain i r where y: "y=stride i r (unpack_cell (c,b))" "r=1 \<or> r= -1"
    unfolding neighbours_def by auto
  obtain j where j: "f c j=i" using surjD[OF s[of c], of i] by auto
  have a: "unpack_cell (local_bit f j (c,b)) \<in> (\<lambda>g. unpack_cell (g (c,b))) ` six (local_bit f) across_face"
    by (rule image_eqI[OF _ local_in_six[of f j]]) simp
  have d: "unpack_cell (across_face i (c,b)) \<in> (\<lambda>g. unpack_cell (g (c,b))) ` six (local_bit f) across_face"
    by (rule image_eqI[OF _ across_in_six[of i f]]) simp
  show "y\<in>(\<lambda>g. unpack_cell (g (c,b))) ` six (local_bit f) across_face"
    using a d y(2) by (cases "b i") (auto simp only: local_unpack[where f=f and c=c and t=j, OF j] across_unpack y(1) if_True if_False)
qed

lemma proper_local:
  assumes s: "\<And>c. surj (f c)"
  shows "proper_six (local_bit f) across_face"
proof -
  have i: "g (g p)=p" if "g\<in>six (local_bit f) across_face" for g p
    using that unfolding six_def by (auto intro: local_involution across_involution)
  show ?thesis unfolding proper_six_def
    by (intro conjI ballI allI i, assumption, rename_tac p, case_tac p, hypsubst) (rule local_edges[OF s])
qed

end
