theory Route_Steps
  imports Route_Swaps
begin

section \<open>Routing one parallel step at a time\<close>

lemma route_stride:
  "stride i r x j = (if j=i then x j+r else x j)"
  by (simp add: stride_def)

lemma route_reverse:
  "stride i 1 (stride i (-1) x)=x" "stride i (-1) (stride i 1 x)=x"
  by (auto simp: fun_eq_iff route_stride)

lemma route_forward:
  assumes eq: "\<And>x. x\<in>K \<Longrightarrow> b x=stride i 1 (a x)"
    and d: "a ` K \<inter> b ` K={}" and ok: "a ` K\<subseteq>oct"
  shows "routable_pairs K a b"
proof -
  have nt: "b x\<notin>a ` K" if x: "x\<in>K" for x using d imageI[OF x, of b] by blast
  have s: "spaced i (a ` K)"
    unfolding spaced_def by (intro ballI, elim imageE, hypsubst, subst eq[symmetric], assumption, rule nt, assumption)
  let ?g = "flip_edges i (a ` K)"
  have ends: "?g (a x)=b x \<and> ?g (b x)=a x" if x: "x\<in>K" for x
  proof -
    have return_step: "stride i (-1) (b x)=a x" by (simp only: eq[OF x] route_reverse)
    show ?thesis
      by (simp only: flip_edges_def imageI[OF x, of a] if_True nt[OF x] if_False return_step)
         (simp only: eq[OF x])
  qed
  have off: "?g z=z" if u: "z\<notin>a ` K" and v: "z\<notin>b ` K" for z
  proof -
    have "stride i (-1) z \<notin> a ` K"
    proof
      assume "stride i (-1) z\<in>a ` K"
      then obtain x where x: "x\<in>K" "stride i (-1) z=a x" by auto
      have "z=b x" by (simp only: eq[OF x(1)] x(2)[symmetric] route_reverse)
      then show False using imageI[OF x(1),of b] v by simp
    qed
    then show ?thesis by (simp add: flip_edges_def u)
  qed
  show ?thesis unfolding routable_pairs_def
    by (rule exI[of _ ?g], rule conjI[OF routed_flip[OF s ok]],
        unfold swaps_at_def, rule conjI, rule ballI, rule ends, assumption,
        intro allI impI, rule off, assumption+)
qed

lemma route_single:
  assumes st: "r=1 \<or> r= -1" and eq: "\<And>x. x\<in>K \<Longrightarrow> b x=stride i r (a x)"
    and d: "a ` K \<inter> b ` K={}" and ok: "a ` K\<subseteq>oct" "b ` K\<subseteq>oct"
  shows "routable_pairs K a b"
using st
proof
  assume 1: "r=1"
  show ?thesis by (rule route_forward[of K b i a, OF _ d ok(1)]) (simp add: eq 1)
next
  assume 2: "r= -1"
  have e: "a x=stride i 1 (b x)" if x: "x\<in>K" for x
    by (simp only: eq[OF x] 2 route_reverse)
  have D: "b ` K \<inter> a ` K={}" using d by auto
  show ?thesis by (rule pairs_symmetric, rule route_forward[OF _ D ok(2),where i=i], rule e, assumption)
qed

definition route_clear :: "'a set \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> int \<Rightarrow> bool" where
  "route_clear K a R \<longleftrightarrow> (\<forall>x\<in>K. \<forall>y\<in>K. x\<noteq>y \<longrightarrow> (\<exists>i. R \<le> abs (a x i - a y i)))"

definition route_delta :: "'a set \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> grid \<Rightarrow> bool" where
  "route_delta K a b d \<longleftrightarrow> (\<forall>x\<in>K. \<forall>i. b x i - a x i=d i)"

lemma route_deltaD: "route_delta K a b d \<Longrightarrow> x\<in>K \<Longrightarrow> b x i - a x i=d i"
  unfolding route_delta_def by simp

lemma clear_step:
  assumes cl: "route_clear K a R"
  shows "route_clear K (\<lambda>x. stride i r (a x)) R"
proof (unfold route_clear_def, intro ballI impI)
  fix x y assume x: "x\<in>K" and y: "y\<in>K" and h: "x\<noteq>y"
  obtain j where j: "R\<le>abs (a x j - a y j)" using cl x y h unfolding route_clear_def by blast
  show "\<exists>j. R\<le>abs (stride i r (a x) j - stride i r (a y) j)"
    by (rule exI[of _ j]) (use j in \<open>auto simp: route_stride\<close>)
qed

lemma route_disjoint:
  assumes cl: "route_clear K a R" and eq: "route_delta K a b d" and nz: "d\<noteq>(\<lambda>_. 0)"
    and bound: "\<And>i. abs (d i) < R"
  shows "a ` K \<inter> b ` K={}"
proof -
  have f: "False" if x: "x\<in>K" and y: "y\<in>K" and h: "a x=b y" for x y
  proof (cases "x=y")
    case True
    have "d=(\<lambda>_. 0)" by (rule ext) (simp only: route_deltaD[OF eq y,symmetric] h[unfolded True] diff_self)
    then show False using nz by simp
  next
    case False
    obtain i where i: "R \<le> abs (a x i - a y i)" using cl x y False unfolding route_clear_def by blast
    show False using i bound[of i] by (simp only: h route_deltaD[OF eq y])
  qed
  show ?thesis using f by auto
qed

definition route_size :: "grid \<Rightarrow> nat" where
  "route_size d=nat (abs (d Ax) + abs (d Ay) + abs (d Az))"

definition route_offset :: "ax \<Rightarrow> int \<Rightarrow> grid" where
  "route_offset i r j=(if j=i then r else 0)"

lemma route_size_less:
  assumes h: "abs (d i - r) < abs (d i)"
  shows "route_size (\<lambda>j. d j - route_offset i r j)<route_size d"
  using h by (cases i) (simp_all add: route_size_def route_offset_def nat_less_iff)

lemma route_sign:
  assumes nz: "(a::int)\<noteq>0"
  obtains r where "r=1 \<or> r= -1" "abs (a-r)<abs a" "a<0 \<longrightarrow> r= -1" "0<a \<longrightarrow> r=1"
proof (cases "0<a")
  case True show ?thesis by (rule that[of 1]) (use True in \<open>auto simp: abs_if\<close>)
next
  case False show ?thesis by (rule that[of "-1"]) (use False nz in \<open>auto simp: abs_if\<close>)
qed

end
