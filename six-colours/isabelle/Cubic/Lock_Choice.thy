theory Lock_Choice
  imports Tight_Sets
begin

section \<open>One choice can be made irrevocable\<close>

context finite_options
begin

definition closed_at where
  "closed_at a U \<longleftrightarrow> U\<subseteq>A \<and> a\<notin>U \<and> finite U \<and> card U = card (options_for f U)"

lemma closed_merge:
  "closed_at a U \<Longrightarrow> closed_at a V \<Longrightarrow> closed_at a (U\<union>V)"
  unfolding closed_at_def by (auto intro: tight_union)

lemma combine_witnesses:
  assumes h: "finite B" and every: "\<And>b. b\<in>B \<Longrightarrow> \<exists>U. closed_at a U \<and> b\<in>options_for f U"
  shows "\<exists>U. closed_at a U \<and> B \<subseteq> options_for f U"
  using h every
proof (induction B rule: finite_induct)
  case empty show ?case by (rule exI[of _ "{}"]) (simp add: closed_at_def)
next
  case (insert b B)
  obtain U where u: "closed_at a U" "B\<subseteq>options_for f U"
    using insert.IH insert.prems by auto
  obtain V where v: "closed_at a V" "b\<in>options_for f V"
    using insert.prems[of b] by auto
  show ?case
    by (rule exI[of _ "U\<union>V"], rule conjI[OF closed_merge[OF u(1) v(1)]])
       (use u(2) v(2) in \<open>auto simp: options_Un\<close>)
qed

lemma free_choice:
  assumes a: "a\<in>A"
  obtains b where "b\<in>f a" "\<And>U. closed_at a U \<Longrightarrow> b\<notin>options_for f U"
proof -
  have "\<exists>b\<in>f a. \<not>(\<exists>U. closed_at a U \<and> b\<in>options_for f U)"
  proof (rule ccontr)
    assume "\<not>(\<exists>b\<in>f a. \<not>(\<exists>U. closed_at a U \<and> b\<in>options_for f U))"
    then have all: "\<And>b. b\<in>f a \<Longrightarrow> \<exists>U. closed_at a U \<and> b\<in>options_for f U" by blast
    obtain U where c: "closed_at a U" and h: "f a \<subseteq> options_for f U"
      using combine_witnesses[OF finite_each[OF a] all] by auto
    from c have u: "U\<subseteq>A" "a\<notin>U" "finite U" "card U=card (options_for f U)"
      unfolding closed_at_def by auto
    have "card (insert a U) \<le> card (options_for f (insert a U))"
      by (rule bound) (use u a in auto)
    then show False using u h by (simp add: Un_absorb1)
  qed
  then show thesis using that by blast
qed

lemma lock_one:
  assumes a: "a\<in>A"
  obtains b where "b\<in>f a" "satisfies_hall A (f(a:={b}))"
proof -
  obtain b where b: "b\<in>f a" and h: "\<And>U. closed_at a U \<Longrightarrow> b\<notin>options_for f U"
    by (rule free_choice[OF a]) (rule that, assumption+)
  let ?g = "f(a:={b})"
  have same: "options_for ?g U = options_for f U" if "a\<notin>U" for U
    using that by (auto simp: options_iff split: if_splits)
  have "satisfies_hall A ?g"
    unfolding satisfies_hall_def
  proof (intro allI impI)
    fix V
    assume v: "V\<subseteq>A" "finite V"
    show "card V \<le> card (options_for ?g V)"
    proof (cases "a\<in>V")
      case False then show ?thesis by (simp only: same[OF False] bound[OF v])
    next
      case True
      let ?U = "V-{a}"
      have fu: "finite ?U" using v(2) by simp
      have g: "options_for ?g V = insert b (options_for f ?U)"
      proof -
        have "options_for ?g V = options_for ?g (insert a ?U)" by (rule arg_cong[where f="options_for ?g"]) (use True in auto)
        also have "\<dots> = insert b (options_for f ?U)" by (subst options_insert, subst same) simp_all
        finally show ?thesis .
      qed
      have cv: "card V = Suc (card ?U)"
        using card.insert_remove[OF v(2), of a] by (simp only: insert_absorb[OF True])
      have au: "?U\<subseteq>A" using v(1) by auto
      have fin: "finite (options_for f ?U)" by (rule range_finite[OF fu au])
      have l: "card ?U \<le> card (options_for f ?U)" by (rule bound[OF au fu])
      show ?thesis
      proof (cases "card ?U=card (options_for f ?U)")
        case True
        have "closed_at a ?U" by (simp add: closed_at_def True au fu v(2))
        then have bfree: "b\<notin>options_for f ?U" by (rule h)
        show ?thesis by (simp only: cv g True card_insert_disjoint[OF fin bfree] order_refl)
      next
        case False
        have "Suc (card ?U) \<le> card (options_for f ?U)" using l False by simp
        also have "\<dots> \<le> card (insert b (options_for f ?U))"
          by (rule card_mono) (auto simp: fin)
        finally show ?thesis by (simp only: cv g)
      qed
    qed
  qed
  then show thesis by (rule that[OF b])
qed

end

end
