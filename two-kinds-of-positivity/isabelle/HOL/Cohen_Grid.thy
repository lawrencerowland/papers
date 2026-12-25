theory Cohen_Grid
  imports "HOL.Vector_Spaces"
begin

section \<open>Finite obstruction in the basic Cohen model\<close>

context vector_space
begin

theorem square_cannot_fit:
  fixes F A B :: "'i set" and coord :: "'i \<Rightarrow> 'b" and supp :: "'b \<Rightarrow> 'i set"
    and v :: "'i \<times> 'i \<Rightarrow> 'b"
  assumes fin: "finite F" "finite A" "finite B"
    and dis: "F\<inter>A={}" "F\<inter>B={}" "A\<inter>B={}"
    and size: "card F + card A + card B < card A * card B"
    and lab: "\<And>i j. i\<in>A \<Longrightarrow> j\<in>B \<Longrightarrow> supp (v (i,j)) = insert i (insert j F)"
    and within: "\<And>x. x\<in>v ` (A\<times>B) \<Longrightarrow> x\<in>span (coord ` supp x)"
  shows "\<not> independent (v ` (A\<times>B))"
proof
  assume ind: "independent (v ` (A\<times>B))"
  have inj: "inj_on v (A\<times>B)"
  proof (rule inj_onI)
    fix x y assume x: "x\<in>A\<times>B" and y: "y\<in>A\<times>B" and eq: "v x=v y"
    obtain i j where i: "i\<in>A" "j\<in>B" "x=(i,j)" using x by auto
    obtain k l where k: "k\<in>A" "l\<in>B" "y=(k,l)" using y by auto
    have same: "insert i (insert j F) = insert k (insert l F)"
      using arg_cong[OF eq, of supp] lab[OF i(1,2)] lab[OF k(1,2)] i k by simp
    have im: "i\<in>insert k (insert l F)" by (subst same[symmetric]) simp
    have jm: "j\<in>insert k (insert l F)" by (subst same[symmetric]) simp
    have "i=k" using im i(1) k(2) dis by blast
    moreover have "j=l" using jm i(2) k(1) dis by blast
    ultimately show "x=y" using i k by simp
  qed
  let ?U = "F\<union>A\<union>B"
  have f: "finite ?U" using fin by simp
  have small: "v ` (A\<times>B) \<subseteq> span (coord ` ?U)"
  proof
    fix x assume x: "x\<in>v ` (A\<times>B)"
    then obtain i j where i: "i\<in>A" "j\<in>B" "x=v (i,j)" by auto
    have sub: "supp x\<subseteq>?U" by (auto simp: i lab)
    show "x\<in>span (coord ` ?U)" by (rule subsetD[OF span_mono[OF image_mono[OF sub]] within[OF x]])
  qed
  have "card A * card B = card (v ` (A\<times>B))" by (simp add: card_image[OF inj] card_cartesian_product)
  also have "\<dots> \<le> card (coord ` ?U)"
    by (rule conjunct2[OF independent_span_bound[OF finite_imageI[OF f] ind small]])
  also have "\<dots> \<le> card ?U" by (rule card_image_le[OF f])
  also have "\<dots> \<le> card (F\<union>A) + card B" by (rule card_Un_le)
  also have "\<dots> \<le> card F + card A + card B" by (rule add_le_mono1[OF card_Un_le])
  finally show False using size by simp
qed

end

end
