theory Route_Swaps
  imports Route_Words
begin

section \<open>Parallel transpositions\<close>

definition swaps_at :: "'a set \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> gm \<Rightarrow> bool" where
 "swaps_at K a b h \<longleftrightarrow> (\<forall>x\<in>K. h (a x)=b x \<and> h (b x)=a x) \<and>
     (\<forall>z. z\<notin>a ` K \<longrightarrow> z\<notin>b ` K \<longrightarrow> h z=z)"

definition routable_pairs :: "'a set \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> ('a \<Rightarrow> grid) \<Rightarrow> bool" where
 "routable_pairs K a b \<longleftrightarrow> (\<exists>h. routed h \<and> swaps_at K a b h)"

lemma swap_at_a: "swaps_at K a b h \<Longrightarrow> x\<in>K \<Longrightarrow> h (a x)=b x"
  by (simp add: swaps_at_def)
lemma swap_at_b: "swaps_at K a b h \<Longrightarrow> x\<in>K \<Longrightarrow> h (b x)=a x"
  by (simp add: swaps_at_def)
lemma swap_away: "swaps_at K a b h \<Longrightarrow> z\<notin>a ` K \<Longrightarrow> z\<notin>b ` K \<Longrightarrow> h z=z"
  by (simp add: swaps_at_def)

lemma swap_involutive: "swaps_at K a b h \<Longrightarrow> h (h z)=z"
  by (cases "z\<in>a ` K", cases "z\<in>b ` K"; auto simp: swaps_at_def)

lemma swap_bij: "swaps_at K a b h \<Longrightarrow> bij h"
  by (rule bij_betw_byWitness[where f'=h]) (auto intro: swap_involutive)

lemma pairs_empty: "routable_pairs {} a b"
  by (simp only: routable_pairs_def, rule exI[of _ id], rule conjI[OF routed_id])
     (simp add: swaps_at_def)

lemma pairs_symmetric: "routable_pairs K a b \<Longrightarrow> routable_pairs K b a"
proof -
  assume h: "routable_pairs K a b"
  then obtain g where g: "routed g" "swaps_at K a b g" unfolding routable_pairs_def by auto
  show ?thesis unfolding routable_pairs_def
    by (rule exI[of _ g], rule conjI[OF g(1)]) (use g(2) in \<open>auto simp: swaps_at_def\<close>)
qed

lemma pairs_extend:
  assumes p: "routable_pairs K a b" and q: "routable_pairs K b c"
    and d: "a ` K \<inter> b ` K={}" "a ` K \<inter> c ` K={}" "b ` K \<inter> c ` K={}"
  shows "routable_pairs K a c"
proof -
  obtain h where h: "routed h" "swaps_at K a b h" using p unfolding routable_pairs_def by auto
  obtain k where k: "routed k" "swaps_at K b c k" using q unfolding routable_pairs_def by auto
  let ?g = "h \<circ> k \<circ> h"
  have z: "k (a x) = a x" "h (c x) = c x" if x: "x\<in>K" for x
    by (rule swap_away[OF k(2)], use x d in blast, use x d in blast,
        rule swap_away[OF h(2)], use x d in blast, use x d in blast)
  have ends: "?g (a x)=c x \<and> ?g (c x)=a x" if x: "x\<in>K" for x
    by (simp only: comp_apply z[OF x] swap_at_a[OF h(2) x] swap_at_b[OF h(2) x]
       swap_at_a[OF k(2) x] swap_at_b[OF k(2) x])
  have off: "?g y=y" if a: "y\<notin>a ` K" and c: "y\<notin>c ` K" for y
  proof (cases "y\<in>b ` K")
    case True then obtain x where x: "x\<in>K" "y=b x" by auto
    show ?thesis by (simp only: comp_apply x(2) z[OF x(1)] swap_at_a[OF h(2) x(1)] swap_at_b[OF h(2) x(1)])
  next
    case False then show ?thesis by (simp only: comp_apply swap_away[OF h(2) a False] swap_away[OF k(2) False c])
  qed
  show ?thesis unfolding routable_pairs_def
    by (rule exI[of _ ?g], rule conjI, intro routed_comp h(1) k(1),
       unfold swaps_at_def, rule conjI, rule ballI, rule ends, assumption,
       intro allI impI off, assumption+)
qed

lemma pairs_union:
  assumes p: "routable_pairs K a b" and q: "routable_pairs L a b"
    and d: "(a ` K \<union> b ` K) \<inter> (a ` L \<union> b ` L)={}"
  shows "routable_pairs (K\<union>L) a b"
proof -
  obtain h where h: "routed h" "swaps_at K a b h" using p unfolding routable_pairs_def by auto
  obtain k where k: "routed k" "swaps_at L a b k" using q unfolding routable_pairs_def by auto
  have first: "(k \<circ> h) (a x) = b x \<and> (k \<circ> h) (b x)=a x" if x: "x\<in>K" for x
  proof -
    have fixed: "k (a x)=a x" "k (b x)=b x"
      by (rule swap_away[OF k(2)], use x d in blast, use x d in blast,
          rule swap_away[OF k(2)], use x d in blast, use x d in blast)
    show ?thesis by (simp only: comp_apply swap_at_a[OF h(2) x] swap_at_b[OF h(2) x] fixed)
  qed
  have second: "(k \<circ> h) (a x) = b x \<and> (k \<circ> h) (b x)=a x" if x: "x\<in>L" for x
  proof -
    have fixed: "h (a x)=a x" "h (b x)=b x"
      by (rule swap_away[OF h(2)], use x d in blast, use x d in blast,
          rule swap_away[OF h(2)], use x d in blast, use x d in blast)
    show ?thesis by (simp only: comp_apply fixed swap_at_a[OF k(2) x] swap_at_b[OF k(2) x])
  qed
  have off: "(k \<circ> h) z=z" if a: "z\<notin>a ` (K\<union>L)" and b: "z\<notin>b ` (K\<union>L)" for z
  proof -
    have e: "h z=z" "k z=z"
      by (rule swap_away[OF h(2)], use a in blast, use b in blast,
          rule swap_away[OF k(2)], use a in blast, use b in blast)
    show ?thesis by (simp only: comp_apply e)
  qed
  show ?thesis unfolding routable_pairs_def
    by (rule exI[of _ "k \<circ> h"], rule conjI[OF routed_comp[OF k(1) h(1)]],
      unfold swaps_at_def, rule conjI, rule ballI, erule UnE, rule first, assumption, rule second, assumption,
      intro allI impI off, assumption+)
qed

lemma pairs_partition:
  assumes a: "inj_on a K" and b: "inj_on b K" and d: "a ` K \<inter> b ` K={}"
    and fin: "finite (f ` K)" and pieces: "\<And>c. c\<in>f ` K \<Longrightarrow> routable_pairs {x\<in>K. f x=c} a b"
  shows "routable_pairs K a b"
proof -
  have h: "routable_pairs {x\<in>K. f x\<in>C} a b" if j: "C\<subseteq>f ` K" and l: "finite C" for C
    using l j
  proof (induction C rule: finite_induct)
    case empty then show ?case by (simp add: pairs_empty)
  next
    case (insert c C)
    let ?A = "{x\<in>K. f x=c}"
    let ?B = "{x\<in>K. f x\<in>C}"
    have split: "{x\<in>K. f x\<in>insert c C} = ?A \<union> ?B" by auto
    have u: "a ` ?A \<inter> a ` ?B={}" using a insert.hyps(2) by (auto simp: inj_on_def)
    have v: "b ` ?A \<inter> b ` ?B={}" using b insert.hyps(2) by (auto simp: inj_on_def)
    have w: "a ` ?A \<inter> b ` ?B={}" "b ` ?A \<inter> a ` ?B={}" using d by blast+
    have z: "c\<in>f ` K" "C\<subseteq>f ` K" using insert.prems by auto
    have r: "(a ` ?A \<union> b ` ?A) \<inter> (a ` ?B \<union> b ` ?B)={}"
      by (simp only: Int_Un_distrib Int_Un_distrib2 u v w Un_empty_left)
    show ?case by (subst split, rule pairs_union[OF pieces[OF z(1)] insert.IH[OF z(2)] r])
  qed
  have "{x\<in>K. f x\<in>f ` K}=K" by auto
  then show ?thesis using h[OF subset_refl fin] by simp
qed

end
