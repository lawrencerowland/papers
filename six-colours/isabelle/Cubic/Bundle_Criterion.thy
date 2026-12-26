theory Bundle_Criterion
  imports Tree_Digits
begin

section \<open>A criterion using finitely many current measurements\<close>

context rails
begin

definition price where
  "price A n i S w = (\<Sum>d\<in>(UNIV::extra set).
    charge n i (trajectory w) (A n i (trajectory w) d) S)"

definition net where
  "net A n i S z = (\<Sum>d\<in>(UNIV::extra set).
    current n (A n i z d) S) / real routes"

lemma price_nn:
  "0 \<le> price A n i S w"
  unfolding price_def by (intro sum_nonneg charge_nonneg)

lemma price_ref:
  assumes test: "\<And>z d. length z=Suc n \<Longrightarrow> valid_bundle n i z (A n i z d)"
  shows "reference_bound (images G) ticket_mass i (Suc n) (price A n i)
     ((real routes * (2+bundleC)) * decay^n)"
  unfolding reference_bound_def
proof (intro conjI allI price_nn)
  fix F::"'x set"
  let ?W = "wordsN (Suc n)::'a script set"
  let ?c = "\<lambda>w d. charge n i (trajectory w) (A n i (trajectory w) d) (start_set i F w)"
  have "(\<Sum>w\<in>?W. Q w * price A n i (start_set i F w) w) =
        (\<Sum>d\<in>UNIV. \<Sum>w\<in>?W. Q w * ?c w d)"
    by (simp only: price_def sum_distrib_left, rule sum.swap)
  also have "\<dots> \<le> (\<Sum>d\<in>(UNIV::extra set). (2+bundleC) * decay^n)"
    by (intro sum_mono, rule routed_estimate[where A="\<lambda>z. A n i z _"], rule test, assumption)
  also have "\<dots> = real routes * (2+bundleC) * decay^n" by (simp add: mult.assoc)
  finally show "(\<Sum>w\<in>?W. Q w * price A n i (start_set i F w) w) \<le>
       real routes * (2+bundleC) * decay^n" .
qed

lemma net_le_price:
  assumes b: "price A n i S w < 1"
  shows "net A n i S (trajectory w) \<le> price A n i S w"
proof -
  let ?c = "\<lambda>d. current n (A n i (trajectory w) d) S"
  have fast: "\<not>slow i n (trajectory w)"
  proof
    assume h: "slow i n (trajectory w)"
    have "price A n i S w = real routes" by (simp add: price_def charge_def h)
    then show False using b routes_pos by simp
  qed
  have "(\<Sum>d\<in>(UNIV::extra set). ?c d) / real routes \<le> (\<Sum>d\<in>(UNIV::extra set). abs (?c d) / real routes)"
    by (simp only: sum_divide_distrib, intro sum_mono divide_right_mono abs_ge_self) simp
  also have "\<dots> \<le> (\<Sum>d\<in>(UNIV::extra set). abs (?c d))"
    by (rule sum_mono, rule divide_le_eq[THEN iffD2, OF _]) (use routes_pos in \<open>auto simp: routes_def\<close>)
  also have "\<dots> = price A n i S w" by (simp add: price_def charge_def fast)
  finally show ?thesis unfolding net_def .
qed

lemma price_covers:
  assumes b: "1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. net A n i S (trajectory (take (Suc n) w)))"
  shows "1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. price A n i S (take (Suc n) w))"
proof (rule ccontr)
  let ?p = "\<lambda>n i. price A n i S (take (Suc n) w)"
  assume bad: "\<not>1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. ?p n i)"
  have small: "?p n i < 1" if h: "n\<in>{N..<H}" for n i
  proof -
    have "?p n i \<le> (\<Sum>j\<in>UNIV. ?p n j)" by (intro member_le_sum price_nn) simp_all
    also have "\<dots> \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. ?p n i)" by (intro member_le_sum sum_nonneg price_nn h) simp
    finally show ?thesis using bad by linarith
  qed
  have "1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. ?p n i)"
    by (rule order_trans[OF b], intro sum_mono net_le_price small)
  then show False using bad by simp
qed

theorem rail_obstruction:
  assumes bundles: "\<And>n i z d. firstN\<le>n \<Longrightarrow> length z=Suc n \<Longrightarrow> valid_bundle n i z (A n i z d)"
    and fin: "\<And>N. finite (K N)"
    and net: "\<And>N W. firstN\<le>N \<Longrightarrow> finite W \<Longrightarrow> (\<And>S. S\<in>W \<Longrightarrow> finite S \<and> K N \<subseteq> S) \<Longrightarrow>
      \<exists>H. \<forall>S\<in>W. \<forall>z. length z=H \<longrightarrow> 1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. net A n i S (take (Suc n) z))"
  shows "\<not> allows_samples (moves G)"
proof (rule obstruction[where F="price A" and K=K and C="real routes * (2+bundleC)"
      and r=decay, OF rail_instructions decay_range(1,2) _ fin])
  show "firstN\<le>n \<Longrightarrow> reference_bound (images G) ticket_mass i (Suc n) (price A n i)
        (real routes * (2+bundleC) * decay^n)" for n i
    by (intro price_ref bundles)
next
  fix N W
  assume a: "firstN\<le>N" "finite W" "\<And>S. S\<in>W \<Longrightarrow> finite S \<and> K N \<subseteq> S"
  from net[OF a] obtain H where h: "\<And>S z. S\<in>W \<Longrightarrow> length z=H \<Longrightarrow>
    1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. net A n i S (take (Suc n) z))" by auto
  show "\<exists>H. \<forall>S\<in>W. \<forall>w. length w=H \<longrightarrow>
      1 \<le> (\<Sum>n\<in>{N..<H}. \<Sum>i\<in>UNIV. price A n i S (take (Suc n) w))"
    by (intro exI[of _ H] ballI allI impI price_covers, simp only: trajectory_prefix)
       (rule h, simp_all)
qed

end

end
