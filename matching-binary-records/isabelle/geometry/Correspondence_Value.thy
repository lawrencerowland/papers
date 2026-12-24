theory Correspondence_Value
  imports Level_Changes
begin

section \<open>The correspondence formula for Gromov–Hausdorff distance\<close>

definition admission :: "('a \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> bool" where
  "admission D E t \<longleftrightarrow> 0 \<le> t \<and> (\<exists>R. (\<forall>u. \<exists>v. R u v) \<and> (\<forall>v. \<exists>u. R u v) \<and>
     (\<forall>u u' v v'. R u v \<longrightarrow> R u' v' \<longrightarrow> abs (D u u' - E v v') \<le> 2*t))"

definition gh :: "('a \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> real) \<Rightarrow> real" where
  "gh D E = Inf {t. admission D E t}"

lemma realised_gh:
  assumes hit: "admission D E t" and low: "\<And>q. admission D E q \<Longrightarrow> t \<le> q"
  shows "gh D E = t"
proof -
  have m: "t \<in> {q. admission D E q}" using hit by simp
  have b: "bdd_below {q. admission D E q}" by (rule bdd_belowI[where m=t]) (simp add: low)
  show ?thesis unfolding gh_def by (rule order_antisym[OF cInf_lower[OF m b] cInf_greatest])
    (use m low in auto)
qed

lemma table_admission:
  assumes hit: "close_table F G f t" and t: "0\<le>t" and onto: "\<And>z. f (f z) = z"
  shows "admission (table F) (table G) t"
proof -
  have s: "\<forall>v. \<exists>u. f u=v" by (meson onto)
  show ?thesis unfolding admission_def by (intro conjI t exI[of _ "\<lambda>u v. f u = v"])
    (use s hit in \<open>auto simp: close_table_def\<close>)
qed

lemma extract_map:
  fixes F G :: "'a labels"
  assumes hit: "admission (table F) (table G) t"
  obtains f where "close_table F G f t"
proof -
  obtain R where tot: "\<forall>u. \<exists>v. R u v" and cost:
    "\<And>u u' v v'. R u v \<Longrightarrow> R u' v' \<Longrightarrow> abs (table F u u' - table G v v') \<le> 2*t"
    using hit unfolding admission_def by blast
  obtain f where sel: "\<forall>u. R u (f u)" using choice[OF tot] by blast
  have "close_table F G f t" unfolding close_table_def using sel cost by blast
  then show thesis by (rule that)
qed

end
