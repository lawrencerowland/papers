theory Movement_Strings
  imports Escape
begin

section \<open>The first n moves and the extra routing step\<close>

definition trajectory :: "'a script \<Rightarrow> directions list" where
  "trajectory w = map (\<lambda>a i. command (a i)) w"

abbreviation Q :: "'a::finite script \<Rightarrow> real" where
  "Q \<equiv> iidW (independent ticket_mass)"

lemma Q_nn: "0 \<le> Q w"
  unfolding iid_joint by (intro prod_nonneg iid_nn ticket_nonneg)

lemma iid_total:
  assumes "(\<Sum>l\<in>UNIV. q l) = 1"
  shows "(\<Sum>w\<in>wordsN n. iidW q w) = 1"
  using walkE_const[where K="\<lambda>_. q" and s="()" and T="\<lambda>_ _. ()" and n=n and c=1, OF assms]
  by (simp add: walkE_def constant_path)

lemma joint_total:
  fixes q :: "'a::finite \<Rightarrow> real"
  assumes "(\<Sum>l\<in>UNIV. q l) = 1"
  shows "(\<Sum>a\<in>(UNIV::('i::finite \<Rightarrow> 'a) set). independent q a) = 1"
  unfolding independent_def using independent_product_sum[where 'a='i and f="\<lambda>_. q"]
  by (simp add: assms)

lemma Q_total: "(\<Sum>w\<in>(wordsN n::'a::finite script set). Q w) = 1"
  by (intro iid_total joint_total ticket_one)

lemma trajectory_length [simp]: "length (trajectory w) = length w"
  by (simp add: trajectory_def)

lemma trajectory_prefix [simp]: "trajectory (take n w) = take n (trajectory w)"
  by (simp add: trajectory_def take_map)

lemma direction_word [simp]: "component i (trajectory w) = map command (component i w)"
  by (simp add: component_def trajectory_def o_def)

definition cells :: "nat \<Rightarrow> nat" where "cells n = n div 64"

definition slow where
  "slow i n z \<longleftrightarrow> length (reduced (take n (component i z))) < cells n"

lemma short_length:
  fixes k n :: nat
  assumes h: "k < cells n"
  shows "1 \<le> (100/99::real)^n * (3/4)^k"
proof -
  have b: "(4/3::real) \<le> (100/99)^64"
  proof -
    have v: "(1::real)+real (64::nat)*(1/99) \<le> (1+1/99)^64"
      by (rule Bernoulli_inequality) simp
    have "(4/3::real) \<le> 1 + real (64::nat) * (1/99)" by simp
    also have "\<dots> \<le> (1+1/99)^64" by (rule v)
    also have "\<dots> = (100/99)^64" by (rule arg_cong[where f="\<lambda>x::real. x^64"]) simp
    finally show ?thesis .
  qed
  have "64*k \<le> 64 * (n div 64)" using h unfolding cells_def by simp
  then have k: "64*k \<le> n" by (rule order_trans[OF _ times_div_less_eq_dividend])
  have "(4/3::real)^k \<le> ((100/99)^64)^k" by (intro power_mono b) simp
  also have "\<dots> \<le> (100/99)^n"
    by (simp only: power_mult[symmetric], intro power_increasing k) simp
  finally have "((4/3)::real)^k * (3/4)^k \<le> (100/99)^n * (3/4)^k"
    by (intro mult_right_mono) simp_all
  then show ?thesis by (simp add: power_mult_distrib[symmetric])
qed

end
