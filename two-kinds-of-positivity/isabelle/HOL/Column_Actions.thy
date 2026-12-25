theory Column_Actions
  imports Countable_Diagrams
begin

section \<open>Transporting an action along an induced embedding\<close>

definition moves ::
  "('a \<Rightarrow> nat) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> ('g::group_add \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> bool" where
  "moves l r X a k \<longleftrightarrow> (\<forall>x\<in>X. a 0 x = x \<and> (\<forall>u. a u x \<in> X \<and>
    (\<forall>v. a u (a v x) = a (u + v) x) \<and> l (a u x) = l x \<and>
    (k < l x \<longrightarrow> a u x = x) \<and> (\<forall>y\<in>X. r (a u x) (a u y) = r x y)))"

locale action_on =
  fixes l :: "'v \<Rightarrow> nat" and r :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and X :: "'v set" and a :: "'g::group_add \<Rightarrow> 'v \<Rightarrow> 'v" and k :: nat
  assumes act: "moves l r X a k"
begin

lemma unit: "x \<in> X \<Longrightarrow> a 0 x = x" using act by (simp add: moves_def)
lemma closed: "x \<in> X \<Longrightarrow> a u x \<in> X" using act by (simp add: moves_def)
lemma mul: "x \<in> X \<Longrightarrow> a u (a v x) = a (u+v) x" using act unfolding moves_def by blast
lemma height: "x \<in> X \<Longrightarrow> l (a u x) = l x" using act unfolding moves_def by blast
lemma fixed: "x \<in> X \<Longrightarrow> k < l x \<Longrightarrow> a u x = x" using act unfolding moves_def by blast
lemma preserves: "x \<in> X \<Longrightarrow> y \<in> X \<Longrightarrow> r (a u x) (a u y) = r x y"
  using act unfolding moves_def by blast

lemma transport:
  assumes ex: "exhibits l r d e X f"
  shows "\<exists>b. moves d e (f ` X) b k \<and> (\<forall>u. \<forall>x\<in>X. b u (f x) = f (a u x))"
proof -
  let ?b = "\<lambda>u y. f (a u (inv_into X f y))"
  from ex have inj: "inj_on f X" and h: "\<And>x. x\<in>X \<Longrightarrow> d (f x) = l x"
    and s: "\<And>x y. x\<in>X \<Longrightarrow> y\<in>X \<Longrightarrow> e (f x) (f y) = r x y" by (auto simp: exhibits_def)
  have tr: "\<And>x u. x \<in> X \<Longrightarrow> ?b u (f x) = f (a u x)"
    by (simp add: inv_into_f_f[OF inj])
  have "moves d e (f ` X) ?b k"
    unfolding moves_def
    by (auto simp: tr h s closed height mul fixed unit preserves intro: imageI)
  then show ?thesis by (intro exI[of _ ?b]) (auto simp: tr)
qed
end

section \<open>Adjoining deep vertices as fixed points\<close>

context column
begin

lemma adjoin_deep:
  fixes a :: "'g::group_add \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes old: "moves l r E a k" and deep: "\<And>x. x\<in>D \<Longrightarrow> Suc k < l x"
  shows "\<exists>b. moves l r (E \<union> D) b k \<and> (\<forall>u. \<forall>x\<in>E. b u x = a u x)"
proof -
  interpret A: action_on l r E a k by unfold_locales (rule old)
  let ?b = "\<lambda>u x. if x\<in>E then a u x else x"
  have far: "\<And>x y u. x\<in>E \<Longrightarrow> y\<in>D \<Longrightarrow> r (a u x) y = r x y"
  proof -
    fix x y u assume xy: "x \<in> E" "y \<in> D"
    show "r (a u x) y = r x y"
    proof (cases "k < l x")
      case True then show ?thesis by (simp add: A.fixed xy)
    next
      case False
      then have "\<not>near (l x) (l y)" using deep[OF xy(2)] unfolding near_def by arith
      then show ?thesis using local_edge[of "a u x" y] local_edge[of x y] A.height[OF xy(1), of u] by auto
    qed
  qed
  have rev: "\<And>x y u. x\<in>D \<Longrightarrow> y\<in>E \<Longrightarrow> r x (a u y) = r x y" by (metis symm far)
  have "moves l r (E \<union> D) ?b k"
    unfolding moves_def
    by (auto simp: A.unit A.closed A.mul A.height A.fixed A.preserves far rev)
  then show ?thesis by (intro exI[of _ ?b]) auto
qed
end

section \<open>The prescribed countable family of copies of one countable set\<close>

locale copies = column l r h + action_on l r F a k
  for l :: "'v \<Rightarrow> nat" and r :: "'v \<Rightarrow> 'v \<Rightarrow> bool" and h :: nat
  and F :: "'v set" and a :: "'g::group_add \<Rightarrow> 'v \<Rightarrow> 'v" and k :: nat +
  fixes R :: "'v set"
  assumes ct: "countable F" "countable R" "countable (UNIV :: 'g set)"
    and disj: "F \<inter> R = {}"
    and shallow: "\<And>x. x \<in> R \<Longrightarrow> 0 < l x \<and> l x \<le> Suc k"
begin

definition space :: "('v + 'g \<times> 'v) set" where
  "space = Inl ` F \<union> Inr ` (UNIV \<times> R)"

definition original :: "('v + 'g \<times> 'v) set" where
  "original = Inl ` F \<union> Inr ` ({0} \<times> R)"

fun vertex :: "('v + 'g \<times> 'v) \<Rightarrow> 'v" where
  "vertex (Inl x) = x"
| "vertex (Inr (u,x)) = x"

fun edge :: "('v + 'g \<times> 'v) \<Rightarrow> ('v + 'g \<times> 'v) \<Rightarrow> bool" where
  "edge (Inl x) (Inl y) = r x y"
| "edge (Inl x) (Inr (v,y)) = r (a (-v) x) y"
| "edge (Inr (u,x)) (Inl y) = r x (a (-u) y)"
| "edge (Inr (u,x)) (Inr (v,y)) = (u=v \<and> r x y)"

fun turn :: "'g \<Rightarrow> ('v + 'g \<times> 'v) \<Rightarrow> ('v + 'g \<times> 'v)" where
  "turn u (Inl x) = Inl (a u x)"
| "turn u (Inr (v,x)) = Inr (u+v,x)"

lemma space_ct: "countable space"
  unfolding space_def by (intro countable_Un countable_image countable_SIGMA ct)

lemma original_exhibits: "exhibits (l \<circ> vertex) edge l r original vertex"
  using disj by (auto simp: exhibits_def inj_on_def original_def unit)

lemma edge_sym: "\<And>x y. x\<in>space \<Longrightarrow> y\<in>space \<Longrightarrow> edge x y = edge y x"
  by (auto simp: space_def symm)

lemma edge_local: "\<And>x y. x\<in>space \<Longrightarrow> y\<in>space \<Longrightarrow> edge x y \<Longrightarrow>
  near ((l \<circ> vertex) x) ((l \<circ> vertex) y)"
  by (auto simp: space_def dest!: local_edge simp: height)

lemma act_space: "moves (l \<circ> vertex) edge space turn (Suc k)"
proof -
  have le: "\<And>x. x\<in>R \<Longrightarrow> l x \<le> Suc k" using shallow by blast
  show ?thesis unfolding moves_def space_def
    by (auto simp: unit closed mul height preserves minus_add add.assoc dest: le) (rule fixed, simp_all)
qed

lemma include_copies:
  "\<exists>Y b. countable Y \<and> F \<union> R \<subseteq> Y \<and> moves l r Y b (Suc k) \<and> (\<forall>u. \<forall>x\<in>F. b u x = a u x)"
proof -
  have sub: "original \<subseteq> space" by (auto simp: space_def original_def)
  have dep: "\<And>x. x \<in> space - original \<Longrightarrow> 0 < (l \<circ> vertex) x \<and> (l \<circ> vertex) x \<le> h"
    by (auto simp: space_def original_def levels dest: shallow)
  have "\<exists>f. exhibits (l \<circ> vertex) edge l r space f \<and> (\<forall>z\<in>original. f z = vertex z) \<and>
        (\<forall>x\<in>space-original. f x \<notin> {})"
    by (rule countable_diagram[OF space_ct _ sub original_exhibits]) (simp, rule dep, assumption, rule edge_sym, assumption+, rule edge_local, assumption+)
  then obtain f where ex: "exhibits (l \<circ> vertex) edge l r space f"
    and agrees: "\<forall>z\<in>original. f z = vertex z" by blast
  interpret B: action_on "l \<circ> vertex" edge space turn "Suc k" by unfold_locales (rule act_space)
  obtain b where b: "moves l r (f ` space) b (Suc k)"
    "\<forall>u. \<forall>x\<in>space. b u (f x) = f (turn u x)" using B.transport[OF ex] by blast
  have cf: "countable (f ` space)" using space_ct by auto
  have left: "\<And>x. x\<in>F \<Longrightarrow> f (Inl x) = x" using agrees by (simp add: original_def)
  have right: "\<And>x. x\<in>R \<Longrightarrow> f (Inr (0,x)) = x" using agrees by (simp add: original_def)
  have keep: "F \<union> R \<subseteq> f ` space"
  proof
    fix x assume "x \<in> F \<union> R"
    then have "\<exists>v\<in>original. x = f v"
    proof
      assume "x \<in> F"
      then show ?thesis by (intro bexI[of _ "Inl x"]) (simp_all add: left original_def)
    next
      assume "x \<in> R"
      then show ?thesis by (intro bexI[of _ "Inr (0,x)"]) (simp_all add: right original_def)
    qed
    with sub show "x \<in> f ` space" by blast
  qed
  have same: "\<forall>u. \<forall>x\<in>F. b u x = a u x"
  proof (intro allI ballI)
    fix u x assume x: "x \<in> F"
    have "Inl x \<in> space" using x by (simp add: space_def)
    then have "b u (f (Inl x)) = f (turn u (Inl x))" using b(2) by blast
    then show "b u x = a u x" by (simp add: left closed x)
  qed
  show ?thesis using cf keep b(1) same by blast
qed

end

section \<open>The one-level bound for an arbitrary countable demand\<close>

context column
begin

theorem enlarge_action:
  fixes a :: "'g::group_add \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes old: "moves l r E a k" and top: "\<And>x. l x = 0 \<Longrightarrow> x \<in> E"
    and ct: "countable E" "countable D" and group_size: "countable (UNIV :: 'g set)" and room: "Suc k < h"
  shows "\<exists>Y b. countable Y \<and> E \<union> D \<subseteq> Y \<and> moves l r Y b (Suc k) \<and>
    (\<forall>u. \<forall>x\<in>E. b u x = a u x) \<and> (\<forall>u. \<forall>x\<in>Y. l x = h \<longrightarrow> b u x = x)"
proof -
  let ?deep = "{x \<in> D. Suc k < l x}"
  let ?F = "E \<union> ?deep"
  let ?R = "D - ?F"
  obtain c where c: "moves l r ?F c k" "\<forall>u. \<forall>x\<in>E. c u x = a u x"
    using adjoin_deep[where D="?deep", OF old] by blast
  have cf: "countable ?F" using ct by auto
  have cr: "countable ?R" using ct by auto
  have pos: "\<And>x. x\<in>?R \<Longrightarrow> 0 < l x" using top by (auto intro: Nat.gr0I)
  interpret T: copies l r h ?F c k ?R
    by unfold_locales (use c(1) cf cr pos group_size in auto)
  obtain Y b where y: "countable Y" "?F \<union> ?R \<subseteq> Y" "moves l r Y b (Suc k)"
    "\<forall>u. \<forall>x\<in>?F. b u x = c u x" using T.include_copies by blast
  have covers: "E \<union> D \<subseteq> Y" using y(2) by blast
  have keeps: "\<forall>u. \<forall>x\<in>E. b u x = a u x" using c(2) y(4) by auto
  have leaves: "\<forall>u. \<forall>x\<in>Y. l x = h \<longrightarrow> b u x = x" using room y(3) unfolding moves_def by auto
  show ?thesis using y(1,3) covers keeps leaves by blast
qed

end

end
