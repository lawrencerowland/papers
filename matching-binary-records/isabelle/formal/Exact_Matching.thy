theory Exact_Matching
  imports Binary_Schedule
begin

section \<open>A single edge suffices, even with a prescribed finite set of free rows\<close>

lemma cancel_equal_flags:
  assumes fa: "finite A" and fb: "finite B" and eq: "odd (card A) = odd (card B)"
  shows "weyl_le (\<lambda>k. parity_at h A k \<noteq> parity_at g B k) 0"
proof (rule eventually_exact)
  show "eventually (\<lambda>k. \<not>(parity_at h A k \<noteq> parity_at g B k)) sequentially"
    using parity_limit[OF fa, of h] parity_limit[OF fb, of g]
    by eventually_elim (simp add: eq)
qed

lemma cancel_seed:
  assumes fa: "finite A" and eq: "odd (card A) = b"
  shows "weyl_le (\<lambda>k. parity_at h A k \<noteq> b) 0"
proof (rule eventually_exact)
  show "eventually (\<lambda>k. \<not>(parity_at h A k \<noteq> b)) sequentially"
    using parity_limit[OF fa, of h] by eventually_elim (simp add: eq)
qed

lemma single_odd:
  "odd (card {j\<in>{i}. P j}) = P i"
proof -
  have eq: "{j\<in>{i}. P j} = (if P i then {i} else {})" by auto
  show ?thesis unfolding eq by simp
qed

lemma avoid_finite:
  assumes f: "finite A"
  shows "finite (\<Union>(snd ` {z\<in>A. finite (snd z)}))"
  by (rule finite_Union) (use f in auto)

context schedule
begin

lemma one_path:
  fixes e :: "nat \<Rightarrow> 'a"
  assumes co: "\<And>n. p n (g (Suc n) (e (Suc n))) = g n (e n)"
      and lx: "\<And>n. l n (g n (e n)) = pr n x"
      and ry: "\<And>n. r n (g n (e n)) = pr n y"
      and nn: "0 \<le> M"
  shows "balances x y (\<lambda>n. {e n}) M"
proof (unfold balances_def, intro conjI allI)
  show "weyl_le (placed W (\<lambda>n. {e n})) M"
    by (rule weyl_mono[OF single_lane_free[OF gaps] nn])
next
  fix n t
  show "weyl_le (\<lambda>k. parity_at (h n) {i\<in>{e n}. g n i=t} k \<noteq>
      parity_at (h (Suc n)) {j\<in>{e (Suc n)}. p n (g (Suc n) j)=t} k) M"
    by (rule weyl_mono[OF _ nn], rule cancel_equal_flags)
       (simp, simp, simp only: single_odd co)
next
  fix n U
  show "weyl_le (\<lambda>k. parity_at (h n) (crosses {e n} (l n \<circ> g n) (r n \<circ> g n) U) k \<noteq>
        ((pr n x \<in> U) \<noteq> (pr n y \<in> U))) M"
    by (rule weyl_mono[OF _ nn], rule cancel_seed)
       (simp, simp only: crosses_def single_odd comp_apply lx ry)
qed

lemma one_charge:
  assumes price: "\<And>n. w n (g n (e n)) \<le> M"
  shows "charges_le (\<lambda>n. {e n}) UNIV M"
proof (unfold charges_le_def, intro allI impI)
  fix n F
  assume "((n,F) \<in> UNIV)" and f: "finite F" and "F \<subseteq> R n"
  show "weyl_le (price_word (den n) (a n \<circ> g n) F {e n}) M"
    by (rule price_word_bound[OF f den_pos]) (simp only: comp_apply exact[symmetric] price)
qed

theorem edge_match:
  fixes b :: "nat \<Rightarrow> 't" and A :: "(nat \<times> 'a set) set"
  assumes live: "\<And>n. b n \<in> T n"
      and co: "\<And>n. p n (b (Suc n)) = b n"
      and lx: "\<And>n. l n (b n) = pr n x"
      and ry: "\<And>n. r n (b n) = pr n y"
      and price: "\<And>n. w n (b n) \<le> d x y"
      and f: "finite A"
  obtains e where "\<And>n. e n \<in> R n"
      "audit x y (\<lambda>n. {e n}) (d x y)"
      "balances x y (\<lambda>n. {e n}) 0"
      "charges_le (\<lambda>n. {e n}) A 0"
proof -
  let ?bad = "\<Union>(snd ` {z\<in>A. finite (snd z)})"
  have fin: "finite ?bad" by (rule avoid_finite[OF f])
  have sel: "\<forall>n. \<exists>i. i \<in> R n \<and> i \<notin> ?bad \<and> g n i = b n"
    by (intro allI) (rule copies[OF live fin, unfolded Bex_def])
  obtain e where mem: "\<And>n. e n \<in> R n" and fresh: "\<And>n. e n \<notin> ?bad"
    and be: "\<And>n. g n (e n) = b n" using choice[OF sel] by blast
  have bal: "balances x y (\<lambda>n. {e n}) M" if "0\<le>M" for M
    by (rule one_path) (simp_all only: be co lx ry that)
  have ch: "charges_le (\<lambda>n. {e n}) UNIV (d x y)"
    by (rule one_charge) (simp only: be price)
  have full: "audit x y (\<lambda>n. {e n}) (d x y)"
    unfolding audit_def by (rule conjI[OF bal[OF pos] ch])
  have free: "charges_le (\<lambda>n. {e n}) A 0"
  proof (unfold charges_le_def, intro allI impI)
    fix n F
    assume i: "(n,F) \<in> A" and ff: "finite F" and "F \<subseteq> R n"
    have "(n,F) \<in> {z\<in>A. finite (snd z)}" using i ff by simp
    then have "F \<in> snd ` {z\<in>A. finite (snd z)}" by (rule image_eqI[of F snd "(n,F)", rotated]) simp
    then have "e n \<notin> F" using fresh[of n] by blast
    then show "weyl_le (price_word (den n) (a n \<circ> g n) F {e n}) 0"
      by (rule price_word_free[OF ff den_pos])
  qed
  show thesis by (rule that[OF mem full bal[OF order_refl] free])
qed

end
end
