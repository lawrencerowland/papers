theory Retaining_Directions
  imports Finite_Planes
begin

section \<open>The pencil identity for a vector-valued sum\<close>

context pencil
begin

lemma vector_sum_lines:
  fixes f :: "'a \<Rightarrow> 'v::real_vector"
  shows "(\<Sum>J\<in>L. sum f J) = sum f U + scaleR (real p) (f origin)"
proof -
  have sub: "\<And>J. J \<in> L \<Longrightarrow> {x\<in>U. x\<in>J} = J" using lines by blast
  have left: "\<And>J. J \<in> L \<Longrightarrow> sum f J = (\<Sum>x\<in>U. if x\<in>J then f x else 0)"
  proof -
    fix J assume j: "J\<in>L"
    show "sum f J = (\<Sum>x\<in>U. if x\<in>J then f x else 0)"
      using sum.inter_filter[OF fU, where g=f and P="\<lambda>x. x\<in>J"] by (simp only: sub[OF j])
  qed
  have right: "\<And>x. x\<in>U \<Longrightarrow> (\<Sum>J\<in>L. if x\<in>J then f x else 0) =
     f x + (if x=origin then scaleR (real p) (f origin) else 0)"
  proof -
    fix x assume x: "x\<in>U"
    have "(\<Sum>J\<in>L. if x\<in>J then f x else 0) = (\<Sum>J\<in>{J\<in>L. x\<in>J}. f x)"
      by (rule sum.inter_filter[symmetric, OF fL])
    also have "\<dots> = scaleR (real (card {J\<in>L. x\<in>J})) (f x)" by (simp add: real_vector.sum_constant_scale)
    also have "\<dots> = f x + (if x=origin then scaleR (real p) (f origin) else 0)"
      by (cases "x=origin") (simp_all add: through[OF x] scaleR_add_left add.commute orig through)
    finally show "(\<Sum>J\<in>L. if x\<in>J then f x else 0) =
     f x + (if x=origin then scaleR (real p) (f origin) else 0)" .
  qed
  have "(\<Sum>J\<in>L. sum f J) = (\<Sum>J\<in>L. \<Sum>x\<in>U. if x\<in>J then f x else 0)" by (rule sum.cong[OF refl left])
  also have "\<dots> = (\<Sum>x\<in>U. \<Sum>J\<in>L. if x\<in>J then f x else 0)" by (rule sum.swap)
  also have "\<dots> = (\<Sum>x\<in>U. f x + (if x=origin then scaleR (real p) (f origin) else 0))" by (rule sum.cong[OF refl right])
  also have "\<dots> = sum f U + scaleR (real p) (f origin)" by (simp add: sum.distrib sum.delta[OF fU] orig)
  finally show ?thesis .
qed

end

section \<open>Sums on direct sums of subgroups\<close>

lemma cell_sub:
  assumes "cell G" "x\<in>G" "y\<in>G"
  shows "x-y\<in>G"
  using assms unfolding cell_def by (metis diff_conv_add_uminus)

lemma direct_sum_inj:
  fixes W :: "'g::ab_group_add set"
  assumes cw: "cell W" and cj: "cell J" and dis: "W \<inter> J = {0}"
  shows "inj_on (\<lambda>(x,w). x+w) (J \<times> W)"
proof -
  have step: "\<And>x y v w. x\<in>J \<Longrightarrow> y\<in>J \<Longrightarrow> v\<in>W \<Longrightarrow> w\<in>W \<Longrightarrow> x+v=y+w \<Longrightarrow> x=y \<and> v=w"
  proof -
    fix x y v w assume h: "x\<in>J" "y\<in>J" "v\<in>W" "w\<in>W" "x+v=y+w"
    have "x-y = w-v" using h(5) by (simp add: algebra_simps)
    then have "x-y \<in> W \<inter> J" using cell_sub[OF cj h(1,2)] cell_sub[OF cw h(4,3)] by simp
    then show "x=y \<and> v=w" using h(5) dis by auto
  qed
  show ?thesis unfolding inj_on_def using step by auto
qed

lemma direct_sum_sum:
  fixes f :: "'g::ab_group_add \<Rightarrow> 'v::comm_monoid_add"
  assumes "cell W" "cell J" "W \<inter> J = {0}"
  shows "sum f (plus_set W J) = (\<Sum>x\<in>J. \<Sum>w\<in>W. f (x+w))"
  unfolding plus_set_def
  by (subst sum.reindex[OF direct_sum_inj[OF assms]]) (simp add: sum.cartesian_product case_prod_beta comp_def)
lemma translation_sum:
  assumes g: "cell G" and w: "w\<in>G"
  shows "(\<Sum>x\<in>G. f (x+w)) = sum f G"
proof -
  have im: "(\<lambda>x. x+w) ` G = G"
  proof
    show "(\<lambda>x. x+w) ` G \<subseteq> G" using g w unfolding cell_def by auto
    show "G \<subseteq> (\<lambda>x. x+w) ` G"
    proof
      fix x assume x: "x\<in>G"
      show "x\<in>(\<lambda>x. x+w) ` G" by (intro image_eqI[of _ _ "x-w"]) (simp_all add: cell_sub[OF g x w])
    qed
  qed
  have inj: "inj_on (\<lambda>x. x+w) G" by (simp add: inj_on_def)
  show ?thesis using sum.reindex[OF inj, of f] im by (simp add: comp_def)
qed

lemma nonzero_on_smaller:
  fixes f :: "'g::ab_group_add \<Rightarrow> 'v::real_vector"
  assumes g: "cell G" and k: "cell K" and sub: "K \<subseteq> G" and nz: "sum f G \<noteq> 0"
    and respects: "\<And>x. x\<in>G \<Longrightarrow> sum f K = 0 \<Longrightarrow> (\<Sum>y\<in>K. f (x+y)) = 0"
  shows "sum f K \<noteq> 0"
proof
  assume z: "sum f K = 0"
  have "0 = (\<Sum>x\<in>G. \<Sum>y\<in>K. f (x+y))" by (rule sym, rule sum.neutral, rule ballI) (rule respects[OF _ z], assumption)
  also have "\<dots> = (\<Sum>y\<in>K. \<Sum>x\<in>G. f (x+y))" by (rule sum.swap)
  also have "\<dots> = (\<Sum>y\<in>K. sum f G)" by (intro sum.cong refl translation_sum[OF g]) (use sub in auto)
  also have "\<dots> = scaleR (real (card K)) (sum f G)" by (rule real_vector.sum_constant_scale)
  finally have zero: "scaleR (real (card K)) (sum f G) = 0" by (rule sym)
  have "card K \<noteq> 0" using k by (auto simp: cell_def card_eq_0_iff)
  with zero nz show False by auto
qed

lemma enlarge_subgroup:
  assumes g: "cell G" and w: "cell W" "W \<subseteq> G" and j: "cell J" "J \<subseteq> G"
    and dis: "W \<inter> J = {0}" and nt: "J \<noteq> {0}"
  shows "W \<subset> plus_set W J \<and> plus_set W J \<subseteq> G"
proof -
  have a: "W \<subseteq> plus_set W J"
  proof
    fix x assume x: "x \<in> W"
    show "x \<in> plus_set W J" unfolding plus_set_def
      by (intro image_eqI[of _ _ "(0,x)"]) (use x j(1) in \<open>auto simp: cell_def\<close>)
  qed
  have b: "J \<subseteq> plus_set W J"
  proof
    fix x assume x: "x \<in> J"
    show "x \<in> plus_set W J" unfolding plus_set_def
      by (intro image_eqI[of _ _ "(x,0)"]) (use x w(1) in \<open>auto simp: cell_def\<close>)
  qed
  have strict: "W \<subset> plus_set W J" using a b dis nt by blast
  have "plus_set W J \<subseteq> G" using g w(2) j(2) unfolding plus_set_def cell_def by auto blast
  then show ?thesis using strict by blast
qed

section \<open>A maximal nonzero sum meets every plane\<close>

definition maximal_nonzero ::
  "'g::ab_group_add set \<Rightarrow> ('g \<Rightarrow> 'v::real_vector) \<Rightarrow> 'g set \<Rightarrow> bool" where
  "maximal_nonzero G f W \<longleftrightarrow> cell W \<and> W \<subseteq> G \<and> sum f W \<noteq> 0 \<and>
    (\<forall>T. cell T \<longrightarrow> T \<subseteq> G \<longrightarrow> W \<subset> T \<longrightarrow> sum f T = 0)"

lemma choose_maximal:
  assumes g: "cell G" and f: "f 0 \<noteq> 0"
  shows "\<exists>W. maximal_nonzero G f W"
proof -
  let ?A = "{W\<in>Pow G. cell W \<and> sum f W \<noteq> 0}"
  have fin: "finite ?A" using g by (simp add: cell_def)
  have z: "{0}\<in>?A" using g f by (simp add: cell_def)
  obtain W where W: "W \<in> ?A" "\<forall>T\<in>?A. W \<subseteq> T \<longrightarrow> W = T" using finite_has_maximal[OF fin] z by blast
  show ?thesis unfolding maximal_nonzero_def by (intro exI[of _ W]) (use W in blast)
qed

lemma vanish_on_larger:
  fixes f :: "'g::ab_group_add \<Rightarrow> 'v::real_vector"
  assumes g: "cell G" and max: "maximal_nonzero G f W"
    and j: "cell J" "J \<subseteq> G" and dis: "W \<inter> J = {0}" and nt: "J \<noteq> {0}"
  shows "(\<Sum>x\<in>J. \<Sum>w\<in>W. f (x+w)) = 0"
proof -
  have w: "cell W" "W \<subseteq> G" using max by (simp_all add: maximal_nonzero_def)
  have more: "W \<subset> plus_set W J \<and> plus_set W J \<subseteq> G" by (rule enlarge_subgroup[OF g w j dis nt])
  have "sum f (plus_set W J) = 0" using max more plus_cell[OF w(1) j(1)] unfolding maximal_nonzero_def by blast
  then show ?thesis by (simp only: direct_sum_sum[OF w(1) j(1) dis])
qed

theorem no_missed_plane:
  fixes f :: "'g::ab_group_add \<Rightarrow> 'v::real_vector"
  assumes g: "cell G" and max: "maximal_nonzero G f W"
    and data: "pencil U L 0 p" "1 < p" "cell U" "U \<subseteq> G" "\<And>J. J\<in>L \<Longrightarrow> cell J"
  shows "W \<inter> U \<noteq> {0}"
proof
  assume dis: "W \<inter> U = {0}"
  interpret D: pencil U L 0 p by (rule data(1))
  let ?a = "\<lambda>x. (\<Sum>w\<in>W. f (x+w))"
  have f0: "?a 0 \<noteq> 0" using max by (simp add: maximal_nonzero_def)
  have nt: "U \<noteq> {0}" using D.area data(2) by (auto simp: nat_mult_eq_1_iff)
  have plane: "sum ?a U = 0" by (rule vanish_on_larger[OF g max data(3,4) dis nt])
  have each: "\<And>J. J\<in>L \<Longrightarrow> sum ?a J = 0"
  proof -
    fix J assume j: "J\<in>L"
    have cell: "cell J" by (rule data(5)[OF j])
    have sub: "J\<subseteq>G" using data(4) D.lines[OF j] by blast
    have j0: "0 \<in> J" using cell by (simp add: cell_def)
    have meet: "W \<inter> J = {0}" using dis D.lines[OF j] j0 by blast
    have big: "J \<noteq> {0}" using D.lines[OF j] data(2) by auto
    show "sum ?a J = 0" by (rule vanish_on_larger[OF g max cell sub meet big])
  qed
  have lhs: "(\<Sum>J\<in>L. sum ?a J) = 0" by (rule sum.neutral) (use each in blast)
  have "scaleR (real p) (?a 0) = 0" using lhs D.vector_sum_lines[of ?a] plane by simp
  then show False using f0 data(2) by auto
qed

context finite_plane
begin
theorem embedded_plane_met:
  assumes g: "cell G" "maximal_nonzero G f W" "range embed \<subseteq> G"
  shows "W \<inter> range embed \<noteq> {0}"
proof -
  have fin: "finite (UNIV::'p set)" by simp
  have small: "card ({0,1}::'p set) \<le> card (UNIV::'p set)" by (rule card_mono[OF fin]) simp
  have p: "1 < card (UNIV::'p set)" using small by simp
  show ?thesis by (rule no_missed_plane[OF g(1,2) plane_pencil p cell_plane g(3)])
    (auto intro: cell_line)
qed
end

section \<open>Removing repetitions when passing to actual orbit sets\<close>

lemma equal_fibre_vector:
  fixes t :: "'a \<Rightarrow> 'b" and f :: "'b \<Rightarrow> 'v::real_vector"
  assumes fin: "finite A" and sizes: "\<And>y. y \<in> t ` A \<Longrightarrow> card {x\<in>A. t x = y} = k"
  shows "(\<Sum>x\<in>A. f (t x)) = scaleR (real k) (\<Sum>y\<in>t ` A. f y)"
proof -
  have "(\<Sum>x\<in>A. f (t x)) = (\<Sum>y\<in>t ` A. \<Sum>x\<in>{x\<in>A. t x = y}. f (t x))"
    by (rule sum.group[symmetric, OF fin finite_imageI[OF fin] subset_refl])
  also have "\<dots> = (\<Sum>y\<in>t ` A. scaleR (real k) (f y))"
  proof (rule sum.cong[OF refl])
    fix y assume y: "y\<in>t ` A"
    have "(\<Sum>x\<in>{x\<in>A. t x = y}. f (t x)) = (\<Sum>x\<in>{x\<in>A. t x = y}. f y)"
      by (rule sum.cong[OF refl]) auto
    also have "\<dots> = scaleR (real k) (f y)" by (simp add: sizes[OF y] real_vector.sum_constant_scale)
    finally show "(\<Sum>x\<in>{x\<in>A. t x = y}. f (t x)) = scaleR (real k) (f y)" .
  qed
  finally show ?thesis by (simp add: scaleR_sum_right)
qed

theorem orbit_set_nonzero:
  fixes G :: "'g::ab_group_add set" and t :: "'g \<Rightarrow> 'v::real_vector"
  assumes fin: "finite G" and zero: "0\<in>G"
    and add: "\<And>u v. u\<in>G \<Longrightarrow> v\<in>G \<Longrightarrow> u+v\<in>G"
    and neg: "\<And>u. u\<in>G \<Longrightarrow> -u\<in>G"
    and respects: "\<And>u v w. u\<in>G \<Longrightarrow> v\<in>G \<Longrightarrow> w\<in>G \<Longrightarrow> t u = t v \<Longrightarrow> t (w+u) = t (w+v)"
    and nz: "sum t G \<noteq> 0"
  shows "(\<Sum>v\<in>t ` G. v) \<noteq> 0"
proof -
  let ?K = "{x\<in>G. t x = t 0}"
  have sizes: "\<And>y. y\<in>t ` G \<Longrightarrow> card {x\<in>G. t x = y} = card ?K"
  proof -
    fix y assume "y \<in> t ` G"
    then obtain u where u: "u\<in>G" "y=t u" by blast
    have eq: "{x\<in>G. t x = y} = (+) u ` ?K"
    proof (rule set_eqI, rule iffI)
      fix x assume "x\<in>{x\<in>G. t x = y}"
      then have x: "x\<in>G" "t x=t u" using u by auto
      have "t (-u+x) = t (-u+u)" by (rule respects[OF x(1) u(1) neg[OF u(1)] x(2)])
      then have "-u+x \<in> ?K" using add[OF neg[OF u(1)] x(1)] by simp
      then show "x \<in> (+) u ` ?K" by (intro image_eqI[of _ _ "-u+x"]) auto
    next
      fix x assume "x \<in> (+) u ` ?K"
      then obtain v where v: "v\<in>G" "t v=t 0" "x=u+v" by blast
      have "t (u+v)=t (u+0)" by (rule respects[OF v(1) zero u(1) v(2)])
      then show "x\<in>{x\<in>G. t x = y}" using v u add[OF u(1) v(1)] by simp
    qed
    show "card {x\<in>G. t x = y} = card ?K" unfolding eq by (rule card_image) (simp add: inj_on_def)
  qed
  have eq: "sum t G = scaleR (real (card ?K)) (\<Sum>v\<in>t ` G. v)"
    using equal_fibre_vector[OF fin sizes, of "\<lambda>v. v"] by simp
  show ?thesis using eq nz by auto
qed


text \<open>Only preservation of equality and of finite zero sums is needed.
  There is no action on the entire ambient set-theoretic universe.\<close>

theorem safe_refinements:
  fixes f :: "'g::ab_group_add \<Rightarrow> 'v::real_vector"
  assumes g: "cell G" and nz: "f 0 \<noteq> 0"
    and vals: "\<And>u v w. u\<in>G \<Longrightarrow> v\<in>G \<Longrightarrow> w\<in>G \<Longrightarrow> f u = f v \<Longrightarrow> f (w+u) = f (w+v)"
    and sums: "\<And>S u. S \<subseteq> G \<Longrightarrow> u \<in> G \<Longrightarrow> sum f S = 0 \<Longrightarrow> (\<Sum>v\<in>S. f (u+v)) = 0"
  shows "\<exists>W. maximal_nonzero G f W \<and> (\<forall>K. cell K \<longrightarrow> K \<subseteq> W \<longrightarrow> (\<Sum>y\<in>f ` K. y) \<noteq> 0)"
proof -
  obtain W where max: "maximal_nonzero G f W" using choose_maximal[where f=f, OF g nz] by blast
  have w: "cell W" "W \<subseteq> G" "sum f W \<noteq> 0" using max unfolding maximal_nonzero_def by auto
  have all: "\<forall>K. cell K \<longrightarrow> K \<subseteq> W \<longrightarrow> (\<Sum>y\<in>f ` K. y) \<noteq> 0"
  proof (intro allI impI)
    fix K assume k: "cell K" "K \<subseteq> W"
    have sub: "K \<subseteq> G" using k w by blast
    have sk: "sum f K \<noteq> 0" by (rule nonzero_on_smaller[OF w(1) k w(3)])
      (rule sums[OF sub], use w(2) in auto)
    show "(\<Sum>y\<in>f ` K. y) \<noteq> 0"
      by (rule orbit_set_nonzero[where t=f, OF _ _ _ _ _ sk]) (use k(1) vals sub in \<open>auto simp: cell_def intro: vals\<close>)
  qed
  show ?thesis using max all by blast
qed

end
