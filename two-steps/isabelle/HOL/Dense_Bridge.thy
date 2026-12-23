section \<open>The dense extension required by the support argument\<close>
theory Dense_Bridge imports Copy_Condition
begin

text \<open>A condition is a countable graph with a countable partial binary
  column at each vertex. We use functions defined everywhere and ignore
  their values off the domain. This gives a preorder. A bijection moves
  the row index of a column and leaves its bit coordinates fixed.\<close>

definition valid_patch :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<rightharpoonup> bool) \<Rightarrow> bool" where
  "valid_patch S R L \<longleftrightarrow> countable S \<and> plain R \<and> (\<forall>x\<in>S. countable (dom (L x)))"

definition refines where
  "refines W H K S R L \<longleftrightarrow> S \<subseteq> W \<and>
    (\<forall>x\<in>S. L x \<subseteq>\<^sub>m K x) \<and> (\<forall>x\<in>S. \<forall>y\<in>S. H x y = R x y)"

lemma old_refines:
  assumes c: "copy_of S R L id W H K"
  shows "refines W H K S R L"
  using c unfolding copy_of_def refines_def by simp

lemma moved_patch:
  assumes v: "valid_patch S R L" and b: "bij f"
  shows "valid_patch (f ` S) (\<lambda>x y. R (inv f x) (inv f y)) (\<lambda>x. L (inv f x))"
proof -
  have c: "countable S" and g: "plain R" and h: "\<forall>x\<in>S. countable (dom (L x))"
    using v unfolding valid_patch_def by blast+
  have sym: "plain (\<lambda>x y. R (inv f x) (inv f y))" using g unfolding plain_def by blast
  have k: "\<forall>x\<in>f ` S. countable (dom (L (inv f x)))"
    using h by (simp add: inv_f_f[OF bij_is_inj[OF b]])
  show ?thesis unfolding valid_patch_def using c sym k by simp
qed

lemma moved_refines:
  assumes c: "copy_of S R L f W H K" and b: "bij f"
  shows "refines W H K (f ` S) (\<lambda>x y. R (inv f x) (inv f y)) (\<lambda>x. L (inv f x))"
proof -
  have s: "f ` S \<subseteq> W" and l: "\<forall>x\<in>S. K (f x)=L x"
    and g: "\<forall>x\<in>S. \<forall>y\<in>S. H (f x) (f y)=R x y" using c unfolding copy_of_def by blast+
  show ?thesis unfolding refines_def by (simp add: s l g inv_f_f[OF bij_is_inj[OF b]])
qed

lemma combined_valid:
  assumes v: "valid_patch S R L" and w: "countable W" and h: "plain H"
    and e: "W=S \<union> f ` S" and a: "copy_of S R L id W H K" and b: "copy_of S R L f W H K"
  shows "valid_patch W H K"
proof -
  have c: "\<forall>x\<in>S. countable (dom (L x))" using v unfolding valid_patch_def by blast
  have x: "\<forall>x\<in>S. K x=L x" using a unfolding copy_of_def by simp
  have y: "\<forall>x\<in>S. K (f x)=L x" using b unfolding copy_of_def by blast
  have ct: "\<forall>x\<in>W. countable (dom (K x))" proof (rule ballI)
    fix z assume z: "z\<in>W"
    show "countable (dom (K z))"
    proof (rule UnE[OF z[unfolded e]])
      assume a: "z\<in>S"
      show ?thesis by (simp only: bspec[OF x a] bspec[OF c a])
    next
      assume "z\<in>f ` S"
      then obtain t where a: "t\<in>S" and b: "z=f t" by blast
      show ?thesis by (simp only: b bspec[OF y a] bspec[OF c a])
    qed
  qed
  show ?thesis unfolding valid_patch_def by (rule conjI[OF w conjI[OF h ct]])
qed

text \<open>F S R L p abbreviates the assertion that the patch forces the
  named finite clique indexed by p into a given family. The two premises
  on F are ordinary monotonicity and the symmetry lemma for a name fixed
  above E. We do not assume a replacement property of the interpreted
  family. This theorem constructs an extension at EVERY input patch.
  The forcing theorem and genericity are applied in the paper.\<close>

theorem dense_bridge:
  fixes S E :: "'a set" and F :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<rightharpoonup> bool) \<Rightarrow> 'a set \<Rightarrow> bool"
  assumes big: "\<not>countable (UNIV::'a set)" and v: "valid_patch S R L" and es: "E \<subseteq> S"
    and mono: "\<And>T A M W H K p. \<lbrakk>valid_patch T A M; valid_patch W H K;
             refines W H K T A M; F T A M p\<rbrakk> \<Longrightarrow> F W H K p"
    and sym: "\<And>f T A M p. \<lbrakk>valid_patch T A M; bij f; \<And>x. x\<in>E \<Longrightarrow> f x=x; F T A M p\<rbrakk> \<Longrightarrow>
         F (f ` T) (\<lambda>x y. A (inv f x) (inv f y)) (\<lambda>x. M (inv f x)) (f ` p)"
    and pa: "p\<subseteq>S" and cp: "joined R p" and fin: "finite p" and member: "F S R L p"
  obtains W H K r where "valid_patch W H K" "refines W H K S R L"
    "finite r" "r\<subseteq>W" "r\<inter>E=p\<inter>E" "F W H K r"
    "\<And>q. \<lbrakk>q\<subseteq>S; joined R q; p\<inter>E=q\<inter>E\<rbrakk> \<Longrightarrow> joined H (q\<union>r)"
proof -
  have ct: "countable S" and g: "plain R" using v unfolding valid_patch_def by blast+
  show thesis
  proof (rule amalgamate[OF big ct es g, where L=L])
    fix f W H K
    assume b: "bij f" and fx: "\<And>x. x\<in>E \<Longrightarrow> f x=x" and w: "countable W" and h: "plain H"
      and e: "W=S \<union> f ` S" and a: "copy_of S R L id W H K" and m: "copy_of S R L f W H K"
      and j: "\<And>p q. \<lbrakk>p\<subseteq>S; q\<subseteq>S; joined R p; joined R q; p\<inter>E=q\<inter>E\<rbrakk> \<Longrightarrow> joined H (q \<union> f ` p)"
      and t: "\<And>p. p\<subseteq>S \<Longrightarrow> f ` p \<inter> E=p\<inter>E"
    have ok: "valid_patch W H K" by (rule combined_valid[OF v w h e a m])
    have u: "F W H K (f ` p)" by (rule mono[OF moved_patch[OF v b] ok moved_refines[OF m b] sym[OF v b fx member]])
    have sub: "f ` p \<subseteq> W" unfolding e using pa by blast
    have all: "\<And>q. \<lbrakk>q\<subseteq>S; joined R q; p\<inter>E=q\<inter>E\<rbrakk> \<Longrightarrow> joined H (q \<union> f ` p)"
      by (rule j[OF pa _ cp], assumption+)
    show thesis by (rule that[OF ok old_refines[OF a] finite_imageI[OF fin] sub t[OF pa] u all])
  qed
qed

end
