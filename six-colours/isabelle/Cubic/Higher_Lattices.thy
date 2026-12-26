theory Higher_Lattices
  imports Restrict_Action
begin

section \<open>The same obstruction in all dimensions at least three\<close>

definition grid_W :: "(('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int)) set" where
  "grid_W = {g. bij g \<and> (\<exists>r::int. \<forall>x j. abs (x j - g x j) \<le> r)}"

definition slice3 :: "(bool option \<Rightarrow> 'i) \<Rightarrow> lattice \<Rightarrow> 'i \<Rightarrow> int" where
  "slice3 f x j =
   (if j=f None then fst x
    else if j=f (Some True) then fst (snd x)
    else if j=f (Some False) then snd (snd x) else 0)"

lemma slice3_inj:
  assumes i: "inj f"
  shows "inj (slice3 f)"
proof (rule injI)
  fix x y
  assume e: "slice3 f x = slice3 f y"
  show "x=y" using fun_cong[OF e,of "f None"] fun_cong[OF e,of "f (Some True)"]
    fun_cong[OF e,of "f (Some False)"]
    by (simp add: slice3_def inj_eq[OF i] prod_eq_iff)
qed

lemma grid_extension:
  assumes i: "inj f" and v: "g\<in>wobbling"
  shows "local_extension (slice3 f) g \<in> grid_W"
proof -
  let ?c = "slice3 f"
  obtain r where g: "bij g" "\<And>x. box_step r x (g x)"
    using v unfolding wobbling_def by auto
  have a: "0\<le>r" using g(2)[of "(0,0,0)"] unfolding box_step_def by linarith
  have b: "abs (y j - local_extension ?c g y j) \<le> r" for y j
  proof (cases "y \<in> range ?c")
    case True
    then obtain x where e: "y=?c x" by auto
    show ?thesis
      by (simp only: e on_extension[OF slice3_inj[OF i]])
         (use a g(2)[of x] in \<open>auto simp: box_step_def slice3_def\<close>)
  next
    case False then show ?thesis by (simp add: local_extension_def a)
  qed
  show ?thesis unfolding grid_W_def
    by (rule CollectI, intro conjI bij_extension[OF slice3_inj[OF i] g(1)],
        rule exI[of _ r], intro allI b)
qed

theorem higher_lattices:
  assumes n: "3 \<le> card (UNIV::'i::finite set)"
  shows "\<not> extensively_amenable (grid_W :: (('i \<Rightarrow> int) \<Rightarrow> ('i \<Rightarrow> int)) set)"
proof -
  obtain f::"bool option \<Rightarrow> 'i" where f: "inj f"
    using card_le_inj[of "UNIV::bool option set" "UNIV::'i set"] n by auto
  show ?thesis
    by (rule extend_obstruction[OF slice3_inj[OF f] _ _ cubic_obstruction])
       (simp add: wobbling_def, rule grid_extension[OF f], assumption)
qed

end
