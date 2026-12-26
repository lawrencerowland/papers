theory Grid_Labels
  imports Six_Base
begin

section \<open>Removing the auxiliary coordinates\<close>

definition pack_cell :: "grid \<Rightarrow> cell" where
  "pack_cell x = ((\<lambda>i. x i div 2), (\<lambda>i. odd (x i)))"

lemma label_unpack [simp]: "unpack_cell (pack_cell x) = x"
proof (rule ext)
  fix i
  show "unpack_cell (pack_cell x) i = x i"
    by (simp add: unpack_cell_def pack_cell_def)
qed

lemma label_pack [simp]: "pack_cell (unpack_cell p)=p"
  by (cases p) (auto simp: unpack_cell_def pack_cell_def fun_eq_iff split: if_splits)

lemma label_inj: "inj unpack_cell"
  by (rule injI) (metis label_pack)

lemma label_grid_size: "card (UNIV::ax set) = 3"
proof -
  have u: "(UNIV::ax set) = {Ax,Ay,Az}" by (auto, case_tac x) auto
  show ?thesis by (subst u) simp
qed

lemma distinct_neighbours:
  assumes r: "r=1 \<or> r= -1" and e: "stride i r x = stride j s x"
  shows "i=j \<and> r=s"
proof -
  have a: "x i + r = (if i=j then x i + s else x i)"
    using fun_cong[OF e, of i] by (simp add: stride_def)
  show ?thesis using a r by (auto split: if_splits)
qed

lemma six_neighbours: "card (neighbours x) = 6"
proof -
  let ?d = "UNIV \<times> {1,-1::int} :: (ax \<times> int) set"
  let ?f = "\<lambda>(i,r). stride i r x"
  have a: "neighbours x = ?f ` ?d" by (auto simp: neighbours_def image_iff)
  have b: "inj_on ?f ?d"
    by (rule inj_onI, simp only: split_paired_all prod.case prod.inject, rule distinct_neighbours) auto
  show ?thesis by (simp only: a card_image[OF b] card_cartesian_product label_grid_size) simp
qed

lemma bij_on_involution:
  assumes k: "\<And>x. g (g x)=x"
  shows "bij g"
  by (rule bij_betw_byWitness[where f'=g]) (simp_all add: k)

lemma valid_hops_bij:
  assumes f: "family L" and g: "g\<in>hops L"
  shows "bij g"
proof -
  obtain i U where u: "(i,U)\<in>L" "g=flip_edges i U" using g by (auto simp: hops_def)
  have sp: "spaced i U" using f u(1) by (auto simp: family_def)
  have a: "stride i (-1) (stride i 1 x)=x" for x by (simp add: stride_def)
  have b: "stride i 1 (stride i (-1) x)=x" for x by (simp add: stride_def)
  have c: "stride i 1 x\<notin>U" if "x\<in>U" for x using sp that by (auto simp: spaced_def)
  show ?thesis by (rule bij_on_involution)
    (auto simp: u(2) flip_edges_def a b c)
qed

definition encoded :: "(cell \<Rightarrow> cell) \<Rightarrow> gm" where
  "encoded g x = unpack_cell (g (pack_cell x))"

lemma enc_comp: "encoded (g \<circ> h) = encoded g \<circ> encoded h"
  by (rule ext) (simp add: encoded_def)

lemma encode_word:
  "encoded (fold id w) = fold id (map encoded w)"
  by (induct w) (simp only: fold.simps list.map id_apply enc_comp, rule ext, simp add: encoded_def, simp only: fold.simps list.map id_apply enc_comp)

lemma encoded_lift:
  assumes h: "h \<in> word_group D"
  shows "encoded h \<in> word_group (encoded ` D)"
proof -
  obtain w where w: "set w\<subseteq>D" "h=fold id w" using h unfolding word_group_def by auto
  show ?thesis unfolding w(2) encode_word by (rule word_in) (use w(1) in auto)
qed

definition grid_labelling :: "gm set \<Rightarrow> bool" where
  "grid_labelling D \<longleftrightarrow> finite D \<and> card D=6 \<and> (\<forall>g\<in>D. \<forall>x. g (g x)=x) \<and>
     (\<forall>x. (\<lambda>g. g x) ` D = neighbours x)"

lemma support_size:
  assumes s: "proper_six A B"
  shows "grid_labelling (encoded ` six A B)"
proof -
  let ?D = "encoded ` six A B"
  have f: "finite ?D" by (simp add: six_def)
  have m: "(\<lambda>g. g x) ` ?D = neighbours x" for x
    by (simp only: image_image encoded_def) (use s[unfolded proper_six_def, THEN conjunct2, THEN spec, of "pack_cell x"] in simp)
  have inv: "\<And>g p. g\<in>six A B \<Longrightarrow> g (g p)=p" using s[unfolded proper_six_def, THEN conjunct1, rule_format] .
  have g: "\<forall>g\<in>?D. \<forall>x. g (g x)=x" by (auto simp: encoded_def inv)
  have low: "6 \<le> card ?D" using card_image_le[OF f,of "\<lambda>g. g (\<lambda>_.0)"] by (simp only: m six_neighbours)
  have high: "card ?D \<le> 6"
  proof -
    have "card ?D \<le> card (six A B)" by (rule card_image_le) (simp add: six_def)
    also have "\<dots> \<le> card (range A) + card (range B)" by (simp only: six_def card_Un_le)
    also have "\<dots> \<le> card (UNIV::ax set) + card (UNIV::ax set)" by (intro add_mono card_image_le) simp_all
    finally show ?thesis by (simp only: label_grid_size)
  qed
  show ?thesis by (simp only: grid_labelling_def f order_antisym[OF high low] g m) (simp add: inv encoded_def)
qed

end
