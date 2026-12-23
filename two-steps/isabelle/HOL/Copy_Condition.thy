section \<open>Copying a labelled graph condition over a countable support\<close>
theory Copy_Condition imports "HOL-Library.Countable_Set"
begin

text \<open>This is a calculation in the ground universe with choice. A label is
  the information specified so far for a vertex. The amalgam keeps these
  fragments exactly on both copies. No order or equality of full generic
  labels is assumed. Only the restrictions of the functions to their
  specified vertex sets matter.\<close>

definition plain :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "plain R \<longleftrightarrow> (\<forall>x. \<not>R x x) \<and> (\<forall>x y. R x y \<longrightarrow> R y x)"

definition joined :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> bool" where
  "joined R A \<longleftrightarrow> (\<forall>x\<in>A. \<forall>y\<in>A. x \<noteq> y \<longrightarrow> R x y)"

definition copy_of where
  "copy_of S R L f W H K \<longleftrightarrow> f ` S \<subseteq> W \<and>
    (\<forall>x\<in>S. K (f x) = L x) \<and> (\<forall>x\<in>S. \<forall>y\<in>S. H (f x) (f y) = R x y)"

lemma swap_outside:
  fixes S E :: "'a set"
  assumes big: "\<not>countable (UNIV::'a set)" and small: "countable S" and inside: "E \<subseteq> S"
  obtains f where "bij f" "\<And>x. f (f x) = x" "\<And>x. x\<in>E \<Longrightarrow> f x=x"
    "\<And>x. x\<in>S-E \<Longrightarrow> f x\<notin>S"
proof -
  have inf: "infinite (-S)"
  proof
    assume "finite (-S)"
    have "countable (S \<union> -S)" by (rule countable_Un[OF small], rule countable_finite, fact)
    thus False using big by simp
  qed
  obtain g :: "nat \<Rightarrow> 'a" where inj: "inj g" and fresh: "range g \<subseteq> -S"
    using infinite_countable_subset[OF inf] by (blast 8)
  let ?A = "S-E"
  have ct: "countable ?A" using small by simp
  define h where "h = g \<circ> to_nat_on ?A"
  have injh: "inj_on h ?A" unfolding h_def by (rule comp_inj_on[OF inj_on_to_nat_on[OF ct]], rule inj_on_subset[OF inj], simp)
  have dis: "\<And>x. h x \<notin> S" using fresh unfolding h_def by auto
  define f where "f x = (if x\<in>?A then h x else if x\<in>h ` ?A then inv_into ?A h x else x)" for x
  have a: "\<And>x. x\<in>?A \<Longrightarrow> f x = h x" by (simp add: f_def)
  have b: "\<And>x. x\<in>?A \<Longrightarrow> f (h x) = x"
  proof -
    fix x assume x: "x\<in>?A"
    have hx: "h x \<notin> ?A" using dis[of x] by (blast 8)
    have y: "h x \<in> h ` ?A" by (rule imageI[OF x])
    show "f (h x) = x" by (simp only: f_def hx if_False y if_True inv_into_f_f[OF injh x])
  qed
  have inv: "\<And>x. f (f x) = x"
  proof -
    fix x
    consider (left) "x\<in>?A" | (moved) y where "y\<in>?A" "x=h y" | (rest) "x\<notin>?A" "x\<notin>h ` ?A" by (blast 8)
    then show "f (f x) = x"
    proof cases
      case left show ?thesis by (simp only: a[OF left] b[OF left])
    next
      case (moved y) show ?thesis by (simp only: moved(2) b[OF moved(1)] a[OF moved(1)])
    next
      case rest then have "f x=x" by (simp only: f_def if_False)
      thus ?thesis by simp
    qed
  qed
  have fx: "\<And>x. x\<in>E \<Longrightarrow> f x=x"
  proof -
    fix x assume x: "x\<in>E"
    have "x\<notin>h ` ?A" using dis x inside by (blast 8)
    thus "f x=x" using x by (simp add: f_def)
  qed
  have off: "\<And>x. x\<in>?A \<Longrightarrow> f x \<notin> S" by (subst a, assumption, rule dis)
  show thesis by (rule that[OF involuntory_imp_bij[OF inv] inv fx off])
qed

definition combine where
  "combine S R f x y \<longleftrightarrow>
    (if x\<in>S \<and> y\<in>S then R x y
     else if f x\<in>S \<and> f y\<in>S then R (f x) (f y)
     else x\<noteq>y)"

lemma joined_Un:
  assumes a: "joined H A" and b: "joined H B" and g: "plain H"
    and c: "\<And>x y. \<lbrakk>x\<in>A; y\<in>B; x\<noteq>y\<rbrakk> \<Longrightarrow> H x y"
  shows "joined H (A\<union>B)"
proof (unfold joined_def, intro ballI impI)
  fix x y assume x: "x\<in>A\<union>B" and y: "y\<in>A\<union>B" and n: "x\<noteq>y"
  have h: "x\<in>B \<Longrightarrow> y\<in>A \<Longrightarrow> H x y" using c[of y x] g n unfolding plain_def by blast
  show "H x y" using x y a b c[of x y] h n unfolding joined_def by (blast 9)
qed

lemma mixed_clique:
  assumes f: "\<And>x. x\<in>E \<Longrightarrow> f x=x"
      and pa: "p\<subseteq>S" and qa: "q\<subseteq>S" and same: "p\<inter>E=q\<inter>E"
      and cp: "joined R p" and cq: "joined R q" and g: "plain H"
      and old: "\<And>x y. \<lbrakk>x\<in>S; y\<in>S\<rbrakk> \<Longrightarrow> H x y = R x y"
      and new: "\<And>x y. \<lbrakk>x\<in>S; y\<in>S\<rbrakk> \<Longrightarrow> H (f x) (f y) = R x y"
      and cross: "\<And>x y. \<lbrakk>x\<in>S-E; y\<in>S-E\<rbrakk> \<Longrightarrow> H x (f y)"
  shows "joined H (q \<union> f ` p)"
proof -
  have left: "joined H q" unfolding joined_def
    by (intro ballI impI, subst old, (erule subsetD[OF qa])+, use cq[unfolded joined_def] in blast)
  have right: "joined H (f ` p)" unfolding joined_def proof (intro ballI impI)
    fix x y assume x: "x\<in>f ` p" and y: "y\<in>f ` p" and n: "x\<noteq>y"
    obtain u where u: "u\<in>p" and ux: "x=f u" using x by blast
    obtain v where v: "v\<in>p" and vy: "y=f v" using y by blast
    have nv: "u\<noteq>v" using ux vy n by auto
    have "R u v" by (rule mp[OF bspec[OF bspec[OF cp[unfolded joined_def] u] v] nv])
    thus "H x y" by (simp only: ux vy new[OF subsetD[OF pa u] subsetD[OF pa v]])
  qed
  have middle: "\<And>x y. \<lbrakk>x\<in>q; y\<in>p; x\<noteq>f y\<rbrakk> \<Longrightarrow> H x (f y)"
  proof -
    fix x y assume x: "x\<in>q" and y: "y\<in>p" and ne: "x\<noteq>f y"
    consider (a) "x\<in>E" | (b) "y\<in>E" | (c) "x\<notin>E" "y\<notin>E" by (blast 8)
    then show "H x (f y)"
    proof cases
      case a
      then have xp: "x \<in> p" using x same by blast
      have "x \<in> f ` p" using imageI[OF xp, of f] f[OF a] by simp
      then show "H x (f y)" by (rule mp[OF bspec[OF bspec[OF right[unfolded joined_def] _] imageI[OF y]] ne])
    next
      case b
      then have "y\<in>q" using y same by blast
      then have vq: "f y \<in> q" by (simp only: f[OF b])
      show "H x (f y)" by (rule mp[OF bspec[OF bspec[OF left[unfolded joined_def] x] vq] ne])
    next
      case c show "H x (f y)" by (rule cross[OF DiffI[OF subsetD[OF qa x] c(1)] DiffI[OF subsetD[OF pa y] c(2)]])
    qed
  qed
  have mid: "\<And>x y. \<lbrakk>x\<in>q; y\<in>f ` p; x\<noteq>y\<rbrakk> \<Longrightarrow> H x y" proof -
    fix x y assume x: "x\<in>q" and y: "y\<in>f ` p" and n: "x\<noteq>y"
    obtain u where u: "u\<in>p" and v: "y=f u" using y by blast
    have nv: "x\<noteq>f u" using n v by blast
    show "H x y" by (simp only: v middle[OF x u nv])
  qed
  show ?thesis by (rule joined_Un[OF left right g mid])
qed

theorem amalgamate:
  fixes S E :: "'a set" and R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and L :: "'a \<Rightarrow> 'b"
  assumes big: "\<not>countable (UNIV::'a set)" and small: "countable S" and inside: "E \<subseteq> S"
    and graph: "plain R"
  obtains f W H K where
    "bij f" "\<And>x. x\<in>E \<Longrightarrow> f x=x" "countable W" "plain H" "W=S \<union> f ` S"
    "copy_of S R L id W H K" "copy_of S R L f W H K"
    "\<And>p q. \<lbrakk>p\<subseteq>S; q\<subseteq>S; joined R p; joined R q; p\<inter>E=q\<inter>E\<rbrakk> \<Longrightarrow>
       joined H (q \<union> f ` p)"
    "\<And>p. p\<subseteq>S \<Longrightarrow> f ` p \<inter> E=p\<inter>E"
proof (rule swap_outside[OF big small inside])
  fix f assume bij: "bij f" and inv: "\<And>x. f (f x)=x" and fixes_E: "\<And>x. x\<in>E \<Longrightarrow> f x=x"
    and off: "\<And>x. x\<in>S-E \<Longrightarrow> f x\<notin>S"
  let ?W = "S \<union> f ` S"
  let ?H = "combine S R f"
  let ?K = "\<lambda>x. if x\<in>S then L x else L (f x)"
  have ct: "countable ?W" using small by simp
  have g: "plain ?H" using graph unfolding plain_def combine_def by auto
  have old: "\<And>x y. \<lbrakk>x\<in>S; y\<in>S\<rbrakk> \<Longrightarrow> ?H x y = R x y" by (simp add: combine_def)
  have stay: "\<And>x. \<lbrakk>x\<in>S; f x\<in>S\<rbrakk> \<Longrightarrow> f x=x" proof -
    fix x assume x: "x\<in>S" and f: "f x\<in>S"
    have "x\<in>E" using f x off[of x] by blast
    thus "f x=x" by (rule fixes_E)
  qed
  have new: "\<And>x y. \<lbrakk>x\<in>S; y\<in>S\<rbrakk> \<Longrightarrow> ?H (f x) (f y)=R x y"
  proof -
    fix x y assume x: "x\<in>S" and y: "y\<in>S"
    show "?H (f x) (f y) = R x y"
    proof (cases "f x\<in>S \<and> f y\<in>S")
      case True
      then have a: "f x=x" and b: "f y=y" using stay[OF x] stay[OF y] by blast+
      show ?thesis by (simp only: a b old[OF x y])
    next
      case False
      show ?thesis by (simp only: combine_def if_not_P[OF False] inv if_P[OF conjI[OF x y]])
    qed
  qed
  have cross: "\<And>x y. \<lbrakk>x\<in>S-E; y\<in>S-E\<rbrakk> \<Longrightarrow> ?H x (f y)"
  proof -
    fix x y assume x: "x\<in>S-E" and y: "y\<in>S-E"
    have ne: "x\<noteq>f y" using x off[OF y] by blast
    show "?H x (f y)" by (simp add: combine_def off[OF x] off[OF y] ne)
  qed
  have ca: "copy_of S R L id ?W ?H ?K" unfolding copy_of_def by (simp add: old)
  have lab: "\<And>x. x\<in>S \<Longrightarrow> ?K (f x)=L x"
  proof -
    fix x assume x: "x\<in>S"
    show "?K (f x)=L x" by (cases "f x\<in>S", simp add: stay[OF x], simp add: inv)
  qed
  have cb: "copy_of S R L f ?W ?H ?K" unfolding copy_of_def
    by (rule conjI[OF Un_upper2], rule conjI, rule ballI, erule lab, intro ballI, rule new, assumption+)
  have mix: "\<And>p q. \<lbrakk>p\<subseteq>S; q\<subseteq>S; joined R p; joined R q; p\<inter>E=q\<inter>E\<rbrakk> \<Longrightarrow>
       joined ?H (q \<union> f ` p)"
      proof -
    fix p q assume p: "p\<subseteq>S" and q: "q\<subseteq>S" and a: "joined R p" and b: "joined R q" and e: "p\<inter>E=q\<inter>E"
    show "joined ?H (q \<union> f ` p)" by (rule mixed_clique[OF fixes_E p q e a b g old new cross])
  qed
  have trace: "\<And>p. p\<subseteq>S \<Longrightarrow> f ` p \<inter> E=p\<inter>E" proof -
    fix p assume "p\<subseteq>S"
    show "f ` p \<inter> E = p\<inter>E"
    proof (intro equalityI subsetI)
      fix x assume x: "x\<in>f ` p \<inter> E"
      then obtain y where y: "y\<in>p" and z: "x=f y" by blast
      have a: "f x=x" by (rule fixes_E[OF IntD2[OF x]])
      have "x=y" by (rule trans[OF sym[OF a] trans[OF arg_cong[OF z, of f] inv[of y]]])
      then show "x\<in>p\<inter>E" using x y by blast
    next
      fix x assume x: "x\<in>p\<inter>E"
      have a: "f x=x" by (rule fixes_E[OF IntD2[OF x]])
      have "f x\<in>f ` p" by (rule imageI[OF IntD1[OF x]])
      then have xx: "x\<in>f ` p" by (simp only: a)
      show "x\<in>f ` p \<inter>E" by (rule IntI[OF xx IntD2[OF x]])
    qed
  qed
  show thesis by (rule that[OF bij fixes_E ct g refl ca cb mix trace])
qed

end
