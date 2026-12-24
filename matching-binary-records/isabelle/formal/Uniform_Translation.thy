theory Uniform_Translation
  imports Pair_Readout
begin

section \<open>Pointwise minimisers that also meet finitely many price rows for free\<close>

definition flip_at :: "(nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> nat \<Rightarrow> 'a set" where
  "flip_at e U n = changes (U n) {e n}"

lemma undo [simp]: "flip_at e (flip_at e U) = U"
  by (rule ext) (simp add: flip_at_def)

lemma single_change: "delta U (flip_at e U) = (\<lambda>n. {e n})"
  by (rule ext) (simp add: flip_at_def delta_def)

context schedule
begin

lemma legal_flip:
  assumes e: "\<And>n. e n \<in> R n" and u: "legal U"
  shows "legal (flip_at e U)"
  unfolding legal_def flip_at_def by (intro allI changes_within) (use u e in \<open>simp_all add: legal_def\<close>)

definition optimal_flip :: "'v \<Rightarrow> 'v \<Rightarrow> (nat \<times> 'a set) set \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> bool" where
  "optimal_flip x y A e \<longleftrightarrow> (\<forall>U. legal U \<longrightarrow>
     legal (flip_at e U) \<and> flip_at e (flip_at e U) = U \<and>
     record_bound x U y (flip_at e U) UNIV (d x y) \<and>
     record_bound x U y (flip_at e U) A 0)"

theorem compatible_translation:
  fixes b :: "nat \<Rightarrow> 't" and A :: "(nat \<times> 'a set) set"
  assumes live: "\<And>n. b n \<in> T n"
      and co: "\<And>n. p n (b (Suc n)) = b n"
      and lx: "\<And>n. l n (b n) = pr n x"
      and ry: "\<And>n. r n (b n) = pr n y"
      and price: "\<And>n. w n (b n) \<le> d x y"
      and f: "finite A"
  shows "\<exists>e. optimal_flip x y A e"
proof -
  obtain e where mem: "\<And>n. e n \<in> R n"
    and both: "audit x y (\<lambda>n. {e n}) (d x y)"
    and all: "balances x y (\<lambda>n. {e n}) 0"
    and free: "charges_le (\<lambda>n. {e n}) A 0"
    by (rule edge_match[where b=b and x=x and y=y and A=A])
       (rule live, rule co, rule lx, rule ry, rule price, rule f, rule that, assumption+)
  show ?thesis
  proof (rule exI[of _ e], unfold optimal_flip_def, intro allI impI)
    fix U
    assume u: "legal U"
    have v: "legal (flip_at e U)" by (rule legal_flip[OF mem u])
    show "legal (flip_at e U) \<and> flip_at e (flip_at e U) = U \<and>
     record_bound x U y (flip_at e U) UNIV (d x y) \<and>
     record_bound x U y (flip_at e U) A 0"
      unfolding read_pair[OF u v] single_change
      using both all free v unfolding audit_def by simp
  qed
qed

definition faithful :: bool where
  "faithful \<longleftrightarrow>
     (\<forall>x y U V M. legal U \<longrightarrow> legal V \<longrightarrow> record_bound x U y V UNIV M \<longrightarrow> d x y \<le> M)
     \<and> (\<forall>x y A. finite A \<longrightarrow> (\<exists>e. optimal_flip x y A e))"

end

end
