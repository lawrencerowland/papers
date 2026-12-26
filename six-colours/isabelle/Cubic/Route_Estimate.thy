theory Route_Estimate
  imports Bundle_Test
begin

section \<open>Removing the conditioning on movement\<close>

lemma disintegrate:
  fixes f :: "'a::finite script \<Rightarrow> real"
  shows "(\<Sum>z\<in>wordsN n. \<Sum>w\<in>scripts z. f w) = (\<Sum>w\<in>wordsN n. f w)"
proof -
  have h: "trajectory ` (wordsN n::'a script set) \<subseteq> wordsN n" by auto
  have e: "(scripts z::'a script set) = {w\<in>wordsN n. trajectory w=z}" if z: "z\<in>wordsN n" for z
  proof (rule set_eqI, rule iffI)
    fix w::"'a script"
    assume a: "w\<in>scripts z"
    then show "w\<in>{w\<in>wordsN n. trajectory w=z}" using scripts_length[OF a] z by simp
  next
    fix w::"'a script"
    show "w\<in>{w\<in>wordsN n. trajectory w=z} \<Longrightarrow> w\<in>scripts z" by simp
  qed
  show ?thesis
    by (subst sum.group[OF wordsN_finite wordsN_finite h, symmetric])
       (rule sum.cong[OF refl], simp add: e)
qed

lemma fibrewise_bound:
  fixes f :: "'a::finite script \<Rightarrow> real"
  assumes bound: "\<And>z. length z=n \<Longrightarrow>
      (\<Sum>w\<in>scripts z. Q w * f w) \<le> (\<Sum>w\<in>(scripts z::'a script set). Q w) * b z"
  shows "(\<Sum>w\<in>wordsN n. Q w * f w) \<le> (\<Sum>w\<in>(wordsN n::'a script set). Q w * b (trajectory w))"
proof -
  have "(\<Sum>w\<in>wordsN n. Q w * f w) = (\<Sum>z\<in>wordsN n. \<Sum>w\<in>scripts z. Q w * f w)"
    by (rule disintegrate[symmetric])
  also have "\<dots> \<le> (\<Sum>z\<in>wordsN n. (\<Sum>w\<in>(scripts z::'a script set). Q w) * b z)"
    by (intro sum_mono bound) simp
  also have "\<dots> = (\<Sum>z\<in>wordsN n. \<Sum>w\<in>(scripts z::'a script set). Q w * b (trajectory w))"
    by (simp only: sum_distrib_right, intro sum.cong refl) simp
  also have "\<dots> = (\<Sum>w\<in>(wordsN n::'a script set). Q w * b (trajectory w))" by (rule disintegrate)
  finally show ?thesis .
qed

context rails
begin

lemma routed_estimate:
  assumes h: "\<And>z. length z=Suc n \<Longrightarrow> valid_bundle n i z (A z)"
  shows "(\<Sum>w\<in>wordsN (Suc n). Q w * charge n i (trajectory w) (A (trajectory w)) (start_set i F w))
      \<le> (2+bundleC) * decay^n"
proof -
  let ?W = "wordsN (Suc n)::'a script set"
  let ?f = "\<lambda>w. charge n i (trajectory w) (A (trajectory w)) (start_set i F w)"
  let ?b = "\<lambda>z. (if slow i n z then 1 else 0) + (1+bundleC)*decay^n"
  have v: "(\<Sum>w\<in>scripts z. Q w * ?f w) \<le> sum Q (scripts z::'a script set) * ?b z"
    if len: "length z = Suc n" for z
  proof -
    have "(\<Sum>w\<in>scripts z. Q w * ?f w) =
        (\<Sum>w\<in>scripts z. Q w * charge n i z (A z) (start_set i F w))"
      by (intro sum.cong refl) simp
    also have "\<dots> \<le> sum Q (scripts z::'a script set) * ?b z" by (rule charge_bound[OF len h[OF len]])
    finally show ?thesis .
  qed
  have "(\<Sum>w\<in>?W. Q w * ?f w) \<le> (\<Sum>w\<in>?W. Q w * ?b (trajectory w))"
    by (rule fibrewise_bound[where b="?b", OF v])
  also have "\<dots> = (\<Sum>w\<in>?W. Q w * (if slow i n (trajectory w) then 1 else 0)) +
      (\<Sum>w\<in>?W. Q w) * ((1+bundleC)*decay^n)"
    by (simp only: distrib_left sum.distrib sum_distrib_right)
  also have "\<dots> \<le> decay^n + 1 * ((1+bundleC)*decay^n)"
    by (simp only: Q_total, rule add_right_mono, rule rare_short_words)
  also have "\<dots> = (2+bundleC)*decay^n" by (simp add: algebra_simps)
  finally show ?thesis .
qed

end

end
