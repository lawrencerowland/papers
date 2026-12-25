theory Marked_Vertices
  imports Main
begin

section \<open>Adding orbits with different stabilisers\<close>

locale orbit_graph =
  fixes act :: "'g::group_add \<Rightarrow> 'a \<Rightarrow> 'a"
    and D B :: "'a set" and r :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes one: "\<And>x. act 0 x=x" and add: "\<And>u v x. act u (act v x) = act (u+v) x"
    and old: "\<And>u x. x\<in>B \<Longrightarrow> act u x\<in>B"
    and perm: "\<And>u x y. x\<in>B \<Longrightarrow> y\<in>B \<Longrightarrow> r (act u x) (act u y) = r x y"
    and reps: "\<And>u x. x\<in>D \<Longrightarrow> x\<notin>B \<Longrightarrow> act u x\<in>D \<Longrightarrow> act u x=x"
    and kernel: "\<And>u x y. x\<in>D \<Longrightarrow> x\<notin>B \<Longrightarrow> act u x=x \<Longrightarrow> y\<in>B \<Longrightarrow> act u y=y"
begin

definition orbit_edge where
  "orbit_edge x y \<longleftrightarrow> (\<exists>u a b. a\<in>D \<and> b\<in>D \<and> r a b \<and> act u a=x \<and> act u b=y)"

lemma reflects:
  assumes p: "x\<in>D" "y\<in>D" "act u x\<in>D" "act u y\<in>D"
  shows "r (act u x) (act u y) = r x y"
proof (cases "x\<in>B")
  case True
  show ?thesis
  proof (cases "y\<in>B")
    case True then show ?thesis by (rule perm[OF \<open>x\<in>B\<close>])
  next
    case False
    have y: "act u y=y" by (rule reps[OF p(2) False p(4)])
    show ?thesis by (simp only: y kernel[OF p(2) False y True])
  qed
next
  case False
  have x: "act u x=x" by (rule reps[OF p(1) False p(3)])
  have y: "act u y=y" by (cases "y\<in>B") (rule kernel[OF p(1) False x], assumption, rule reps[OF p(2) _ p(4)], assumption)
  show ?thesis by (simp only: x y)
qed

theorem orbit_extension:
  assumes x: "x\<in>D" and y: "y\<in>D"
  shows "orbit_edge x y \<longleftrightarrow> r x y"
proof
  assume "orbit_edge x y"
  then obtain u a b where h: "a\<in>D" "b\<in>D" "r a b" "act u a=x" "act u b=y"
    unfolding orbit_edge_def by blast
  have ax: "act u a\<in>D" and byy: "act u b\<in>D" using x y h by auto
  show "r x y" using reflects[OF h(1,2) ax byy] h(3-5) by simp
next
  assume r: "r x y"
  show "orbit_edge x y" unfolding orbit_edge_def
    by (rule exI[of _ 0], rule exI[of _ x], rule exI[of _ y]) (simp add: x y r one)
qed

lemma equivariant:
  assumes "orbit_edge x y"
  shows "orbit_edge (act v x) (act v y)"
proof -
  obtain u a b where h: "a\<in>D" "b\<in>D" "r a b" "act u a=x" "act u b=y"
    using assms unfolding orbit_edge_def by blast
  show ?thesis unfolding orbit_edge_def
    by (rule exI[of _ "v+u"], rule exI[of _ a], rule exI[of _ b]) (simp add: add[symmetric] h)
qed

theorem orbit_invariant: "orbit_edge (act v x) (act v y) \<longleftrightarrow> orbit_edge x y"
  using equivariant[of "act v x" "act v y" "-v"] equivariant[of x y v] by (auto simp: add one)

end

section \<open>A motion of the last factor acts compatibly in each entry\<close>

theorem last_mark:
  fixes A :: "'i \<Rightarrow> 'v set" and height level :: "'v \<Rightarrow> nat"
    and step :: "nat \<Rightarrow> 'v \<Rightarrow> 'v" and edge :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes fin: "finite (\<Union>i\<in>I. A i)"
    and used: "\<exists>i\<in>I. \<exists>v\<in>A i. 0<height v"
    and moves: "\<And>m x. 0<m \<Longrightarrow> x\<in>(\<Union>i\<in>I. A i) \<Longrightarrow> height x=m \<Longrightarrow> step m x\<noteq>x"
    and low_fix: "\<And>m x. x\<in>(\<Union>i\<in>I. A i) \<Longrightarrow> height x<m \<Longrightarrow> step m x=x"
    and level: "\<And>m x. level (step m x)=level x"
    and common: "\<And>x y. x\<in>(\<Union>i\<in>I. A i) \<Longrightarrow> y\<in>(\<Union>i\<in>I. A i) \<Longrightarrow> 0<height x \<Longrightarrow>
                       height x=height y \<Longrightarrow> level x=level y"
    and preserve: "\<And>m x y. edge (step m x) (step m y) = edge x y"
    and distinguish: "\<And>i x y. i\<in>I \<Longrightarrow> x\<in>A i \<Longrightarrow> y\<in>A i \<Longrightarrow> x\<noteq>y \<Longrightarrow> level x=level y \<Longrightarrow> 0<height x \<Longrightarrow>
                       \<exists>z\<in>A i. level z\<noteq>level x \<and> edge x z \<noteq> edge y z"
  shows "\<exists>m>0. (\<exists>i\<in>I. step m ` A i \<noteq> A i) \<and> (\<forall>i\<in>I. \<forall>x\<in>A i. step m x\<in>A i \<longrightarrow> step m x=x)"
proof -
  let ?U = "\<Union>i\<in>I. A i"
  let ?m = "Max (height ` ?U)"
  have ft: "finite (height ` ?U)" by (rule finite_imageI[OF fin])
  have hi: "\<And>x. x\<in>?U \<Longrightarrow> height x\<le>?m" by (rule Max_ge[OF ft]) auto
  obtain u where u: "u\<in>?U" "0<height u" using used by blast
  have pos: "0<?m" by (rule less_le_trans[OF u(2) hi[OF u(1)]])
  have ov: "\<And>i x. i\<in>I \<Longrightarrow> x\<in>A i \<Longrightarrow> step ?m x \<in> A i \<Longrightarrow> step ?m x=x"
  proof -
    fix i x assume i: "i\<in>I" and x: "x\<in>A i" and inA: "step ?m x\<in>A i"
    have inU: "x\<in>?U" using i x by blast
    show "step ?m x=x"
    proof (rule ccontr)
      assume ne: "step ?m x\<noteq>x"
      have high: "height x=?m" using low_fix[OF inU, of "?m"] hi[OF inU] ne by (metis order_less_le)
      have now: "0<height x" using high pos by simp
      obtain z where z: "z\<in>A i" "level z\<noteq>level x" "edge x z \<noteq> edge (step ?m x) z"
        using distinguish[OF i x inA not_sym[OF ne] level[symmetric] now] by blast
      have uz: "z\<in>?U" using i z(1) by blast
      have "height x\<noteq>height z" using common[OF inU uz now] z(2) by auto
      then have low: "height z<?m" using high hi[OF uz] by simp
      have "step ?m z=z" by (rule low_fix[OF uz low])
      then show False using preserve[of ?m x z] z(3) by simp
    qed
  qed
  have nz: "height ` ?U\<noteq>{}" using u by blast
  obtain y j where top: "j\<in>I" "y\<in>A j" "height y=?m"
    using Max_in[OF ft nz] by auto
  have my: "step ?m y\<noteq>y" by (rule moves[OF pos _ top(3)]) (use top(1,2) in blast)
  have "step ?m ` A j \<noteq> A j" using my ov[OF top(1,2)] imageI[OF top(2), of "step ?m"] by auto
  then show ?thesis by (rule_tac x="?m" in exI) (use pos ov top(1) in blast)
qed

end
