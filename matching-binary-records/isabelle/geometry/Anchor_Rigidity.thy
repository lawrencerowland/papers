theory Anchor_Rigidity
  imports Marked_Trees
begin

section \<open>Any map of distortion below two must fix every anchor\<close>

lemma near_ray:
  assumes g: "readings G" and close: "abs (32 - table G u v) < 2"
  shows "\<exists>i j. u = Inl i \<and> v = Inl j \<and> adjacent i j"
proof -
  have far: "\<not> abs (32 - link G i xs) < 2" for i xs
    using link_bounds[OF g, of i xs] by linarith
  show ?thesis using close by (cases u; cases v; auto simp: far split: if_splits)
qed

lemma near_root:
  assumes g: "readings G" and c: "abs (28 - table G (Inl i) v) < 2"
  shows "i=0"
proof (cases v)
  case (Inl j)
  with c show ?thesis by (auto split: if_splits)
next
  case (Inr xs)
  have "0 \<le> G xs ((i-2) div 2)" using g unfolding readings_def by blast
  with c Inr show ?thesis by (auto simp: link_def split: if_splits; linarith)
qed

lemma ray_map:
  assumes z: "f 0 = 0" and inj: "inj f" and adj: "\<And>n. adjacent (f n) (f (Suc n))"
  shows "f n = n"
proof -
  have "f n = n \<and> f (Suc n) = Suc n" for n
  proof (induction n)
    case 0
    show ?case using z adj[of 0] by (auto simp: adjacent_def)
  next
    case (Suc n)
    have "f (Suc (Suc n)) \<noteq> f n" using inj by (simp add: inj_eq)
    with Suc.IH adj[of "Suc n"] show ?case by (auto simp: adjacent_def)
  qed
  then show ?thesis by blast
qed

definition close_table :: "'a labels \<Rightarrow> 'a labels \<Rightarrow> ('a room \<Rightarrow> 'a room) \<Rightarrow> real \<Rightarrow> bool" where
  "close_table F G f t \<longleftrightarrow> (\<forall>u v. abs (table F u v - table G (f u) (f v)) \<le> 2*t)"

locale small_map =
  fixes F G :: "'a labels" and f :: "'a room \<Rightarrow> 'a room" and t :: real
  assumes known: "readings F" and target: "readings G"
    and small: "t<1" and close: "close_table F G f t"
begin

lemma estimate:
  "abs (table F u v - table G (f u) (f v)) \<le> 2*t"
  using close unfolding close_table_def by blast

lemma error:
  "abs (table F u v - table G (f u) (f v)) < 2"
  using estimate[of u v] small by linarith

lemma embedding: "inj f"
proof (rule injI)
  fix u v assume e: "f u=f v"
  show "u=v"
  proof (rule ccontr)
    assume ne: "u\<noteq>v"
    have "abs (table F u v) < 2" using error[of u v] by (simp add: e)
    with bounds_table[OF known ne] show False by linarith
  qed
qed

lemma along_ray:
  "\<exists>i j. f (Inl n) = Inl i \<and> f (Inl (Suc n)) = Inl j \<and> adjacent i j"
  by (rule near_ray[OF target]) (use error[of "Inl n" "Inl (Suc n)"] in \<open>simp add: adjacent_def\<close>)

lemma anchors [simp]: "f (Inl n) = Inl n"
proof -
  obtain a where lab: "\<And>m. f (Inl m) = Inl (a m)"
    using along_ray by metis
  have z: "a 0 = 0"
    by (rule near_root[OF target, where v="f (Inr [])"])
       (use error[of "Inl 0" "Inr []"] in \<open>simp add: link_def lab\<close>)
  have ad: "adjacent (a i) (a (Suc i))" for i using along_ray[of i] by (auto simp: lab)
  have ii: "inj a" by (rule injI) (metis embedding injD lab sum.inject(1))
  show ?thesis using ray_map[OF z ii ad, of n] lab[of n] by simp
qed

end
end
