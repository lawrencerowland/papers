theory Stations
  imports Edge_Codes
begin

section \<open>Shared base vertices and private additional points\<close>

type_synonym station = "vertex \<times> bool \<times> nat \<times> bool"

definition base :: "vertex \<Rightarrow> station" where
  "base v = (v,False,0,False)"

definition site :: "link \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> station" where
  "site e k b = (if k=0 then base (end_at e b) else (fst e,snd e,k,b))"

fun valid :: "station \<Rightarrow> bool" where
  "valid ((u,j,t),a,k,b) \<longleftrightarrow> live (u,j,t) \<and> k \<le> length u"

lemma site_valid:
  assumes "e\<in>E" "k \<le> length (past e)"
  shows "valid (site e k b)"
proof (cases "k=0")
  case True
  have "live (end_at e b)" using assms(1) by (rule end_live)
  then show ?thesis by (cases "end_at e b") (auto simp: site_def True base_def)
next
  case False then show ?thesis using assms by (cases e) (auto simp: site_def source_def)
qed

lemma site_distinct:
  assumes e: "e\<in>E" and f: "f\<in>E" and i: "tone e=tone f" and p: "site e t b=site f u c"
  shows "e=f \<and> t=u \<and> b=c"
proof (cases "t=0")
  case True
  then have z: "u=0" using p by (auto simp: site_def base_def split: if_splits)
  have a: "end_at e b = end_at f c" using p by (simp add: site_def True z base_def)
  show ?thesis using base_matching[OF e f i a] True z by simp
next
  case False
  then have z: "u\<noteq>0" using p by (auto simp: site_def base_def split: if_splits)
  have x: "fst e=fst f \<and> snd e=snd f \<and> t=u \<and> b=c" using p by (simp add: site_def False z)
  show ?thesis by (intro conjI, rule prod_eqI) (use x in simp_all)
qed

interpretation model: rails E tone past site serial
  by unfold_locales (rule site_distinct, assumption+)

abbreviation move where "move \<equiv> model.G"

lemma instructions_move:
  "instructions (\<lambda>x l. move i l x) ticket_mass reverse_ticket None"
  by (rule model.rail_instructions)

lemma valid_image: "valid (move i l x) \<longleftrightarrow> valid x"
proof (cases rule: model.on_or_idle[where i=i and x=x])
  assume "\<And>k. move i k x=x" then show ?thesis by simp
next
  fix e t b
  assume a: "e\<in>E" "tone e=i" "t\<le>length (past e)" "x=site e t b"
  show ?thesis by (simp only: a(4) model.step_on[OF a(1-3)] site_valid[OF a(1,3)]
      site_valid[OF a(1) model.closed[OF a(3)]])
qed

lemma off_valid: assumes bad: "\<not>valid x" shows "move i l x=x"
proof (cases rule: model.on_or_idle[where i=i and x=x])
  assume "\<And>k. move i k x=x" then show ?thesis by simp
next
  fix e t b
  assume a: "e\<in>E" "tone e=i" "t\<le>length (past e)" "x=site e t b"
  then show ?thesis using bad site_valid[OF a(1,3), of b] by simp
qed

lemma model_diff:
  "model.diff e S = mark S (base (fst e)) - mark S (base (tip e))"
  by (simp add: model.diff_def site_def end_at_def)

end
