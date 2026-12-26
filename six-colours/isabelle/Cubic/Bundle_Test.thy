theory Bundle_Test
  imports Current_Scale
begin

section \<open>One set of current carrying edges for a fixed route\<close>

context rails
begin

definition valid_bundle where
  "valid_bundle n i z A \<longleftrightarrow>
      finite A \<and> card A \<le> routes ^ n * (degreeN + height n) \<and>
      (\<forall>e\<in>A. e\<in>E \<and> tone e=i \<and> past e = take n (component i z)) \<and>
      (\<forall>e\<in>A. \<forall>f\<in>A. e\<noteq>f \<longrightarrow> (\<exists>k<cells n. code e k \<noteq> code f k))"

definition current where
  "current n A S = (\<Sum>e\<in>A. diff e S) / widthN n"

lemma current_square:
  assumes z: "length z=Suc n" and fast: "\<not> slow i n z" and B: "valid_bundle n i z A"
  shows "(\<Sum>w\<in>scripts z. Q w * current n A (start_set i F w)^2) \<le>
      (\<Sum>w\<in>(scripts z::'a script set). Q w) * (bundleC * (1/2)^n)"
proof -
  let ?W = "scripts z::'a script set"
  let ?f = "\<lambda>e w. diff e (start_set i F w)"
  from B have fin: "finite A" and bound: "card A \<le> routes^n * (degreeN + height n)"
    and edge: "\<And>e. e\<in>A \<Longrightarrow> e\<in>E \<and> tone e=i \<and> past e = take n (component i z)"
    and sep: "\<And>e f. e\<in>A \<Longrightarrow> f\<in>A \<Longrightarrow> e\<noteq>f \<Longrightarrow> \<exists>k<cells n. code e k \<noteq> code f k"
    unfolding valid_bundle_def by auto
  have cross: "(\<Sum>w\<in>?W. Q w * (?f e w * ?f g w)) = 0" if e: "e\<in>A" and g: "g\<in>A" and ne: "e\<noteq>g" for e g
    by (rule pair_zero[OF z fast _ _ _ _ _ _ sep[OF e g ne]])
       (use edge[OF e] edge[OF g] in auto)
  have sq: "(\<Sum>w\<in>?W. Q w * (\<Sum>e\<in>A. ?f e w)^2) \<le> sum Q ?W * real (card A)"
    by (rule weighted_square_sum[OF fin Q_nn _ cross]) (rule diff_square)
  have "(\<Sum>w\<in>?W. Q w * current n A (start_set i F w)^2) =
      (\<Sum>w\<in>?W. Q w * (\<Sum>e\<in>A. ?f e w)^2) / widthN n^2"
    by (simp only: current_def power_divide times_divide_eq_right, simp only: sum_divide_distrib)
  also have "\<dots> \<le> sum Q ?W * real (card A) / widthN n^2"
    by (intro divide_right_mono sq zero_le_power2)
  also have "\<dots> \<le> sum Q ?W * (bundleC * (1/2)^n)"
    by (simp only: times_divide_eq_right[symmetric], intro mult_left_mono variance_scale[OF bound] sum_nonneg Q_nn)
  finally show ?thesis .
qed

definition charge where
  "charge n i z A S = (if slow i n z then 1 else abs (current n A S))"

lemma charge_nonneg [simp]: "0\<le>charge n i z A S" by (simp add: charge_def)

lemma charge_bound:
  assumes z: "length z=Suc n" and B: "valid_bundle n i z A"
  shows "(\<Sum>w\<in>scripts z. Q w * charge n i z A (start_set i F w)) \<le>
      (\<Sum>w\<in>(scripts z::'a script set). Q w) * ((if slow i n z then 1 else 0) + (1+bundleC)*decay^n)"
proof -
  let ?W = "scripts z::'a script set"
  have m: "0 \<le> sum Q ?W" by (intro sum_nonneg Q_nn)
  show ?thesis
  proof (cases "slow i n z")
    case True
    have k: "0 \<le> (1+bundleC)*decay^n"
      by (intro mult_nonneg_nonneg zero_le_power decay_range add_nonneg_nonneg less_imp_le bundle_pos) simp_all
    then have "sum Q ?W * 1 \<le> sum Q ?W * (1 + (1+bundleC)*decay^n)"
      by (intro mult_left_mono m) simp
    then show ?thesis by (simp add: charge_def True)
  next
    case False
    have t: "0<(3/4::real)^n" by simp
    have h: "(\<Sum>w\<in>?W. Q w * abs (current n A (start_set i F w))) \<le>
        sum Q ?W * ((3/4)^n + (bundleC * (1/2)^n)/(3/4)^n)"
      by (rule weighted_absolute_sum[OF Q_nn t]) (rule current_square[OF z False B])
    also have "\<dots> \<le> sum Q ?W * ((1+bundleC)*decay^n)"
      by (intro mult_left_mono m trade_scale)
    finally show ?thesis by (simp add: charge_def False)
  qed
qed

end

end
