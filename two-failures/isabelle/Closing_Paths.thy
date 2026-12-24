section \<open>All missing ancestors can be supplied at once\<close>
theory Closing_Paths imports Tree_Structure
begin

lemma close_points:
  assumes t: "rooted(T,r,d,J)" and a: "A\<in>Fin(T)"
  shows "\<exists>B\<in>Fin(T). A\<subseteq>B \<and> ancestors(T,B,J)"
using a
proof (induct rule: Fin_induct)
  case 0 show ?case by (rule bexI[where x=0], simp_all add: ancestors_def)
next
  case (cons v A)
  obtain B where b: "B\<in>Fin(T)" "A\<subseteq>B" "ancestors(T,B,J)" using cons.hyps(4) by blast
  obtain C where c: "C\<in>Fin(T)" "v\<in>C" "ancestors(T,C,J)" using root_finite_path[OF t cons.hyps(1)] by blast
  show ?case by (rule bexI[OF _ Fin_UnI[OF b(1) c(1)]], use b c in \<open>unfold ancestors_def, blast\<close>)
qed

lemma close_colouring:
  assumes t: "rooted(T,r,d,J)" and p: "p\<in>palettes(T,r)"
  shows "\<exists>q\<in>palettes(T,r). p\<subseteq>q \<and> ancestors(T,seen(r,q),J)"
proof -
  have rt: "r\<in>T" using t unfolding rooted_def by blast
  obtain B where b: "B\<in>Fin(T)" "seen(r,p)\<subseteq>B" "ancestors(T,B,J)"
    using close_points[OF t seen_fin[OF rt p]] by blast
  let ?C = "B-seen(r,p)"
  let ?A = "{\<langle>x,0\<rangle>. x\<in>?C}"
  have a: "Finite(?A)" by (rule Finite_RepFun[OF Finite_Diff[OF Fin_into_Finite[OF b(1)]]])
  have u: "?A\<subseteq>tokens(T,r)" using FinD[OF b(1)] unfolding tokens_def seen_def by auto
  have f: "p\<union>?A\<in>Fin(tokens(T,r))" by (rule Fin_UnI[OF conjunct1[OF graphD[OF p]] Finite_Fin[OF a u]])
  have h: "consistent_bits(p\<union>?A)"
    using conjunct2[OF conjunct2[OF graphD[OF p]]] unfolding consistent_bits_def seen_def by auto
  have l: "p\<union>?A\<in>palettes(T,r)" using f h unfolding palettes_def by simp
  have e: "seen(r,p\<union>?A)=B" using b(2) unfolding seen_def by auto
  show ?thesis by (rule bexI[OF _ l], auto simp: e b(3))
qed

lemma nat_up:
  assumes a: "a\<in>nat" and b: "b\<in>nat"
  shows "a\<subseteq>b \<or> b\<subseteq>a"
  using Ord_linear[OF nat_into_Ord[OF a] nat_into_Ord[OF b]] nat_into_Ord[OF a] nat_into_Ord[OF b]
    by (blast intro: Ord_trans)

lemma finite_height:
  assumes t: "rooted(T,r,d,J)" and n: "n\<in>nat" and a: "A\<in>Fin(T)"
  shows "\<exists>h\<in>nat. n\<subseteq>h \<and> (\<forall>x\<in>A. d(x)\<subseteq>h)"
using a
proof (induct rule: Fin_induct)
  case 0 show ?case by (rule bexI[OF _ n], simp)
next
  case (cons v A)
  obtain k where k: "k\<in>nat" "n\<subseteq>k" "\<forall>x\<in>A. d(x)\<subseteq>k" using cons.hyps(4) by blast
  have v: "d(v)\<in>nat" using t cons.hyps(1) unfolding rooted_def by blast
  show ?case
  proof (rule disjE[OF nat_up[OF k(1) v]])
    assume "k\<subseteq>d(v)" then show ?case by (rule_tac x="d(v)" in bexI, use k v in auto)
  next
    assume "d(v)\<subseteq>k" then show ?case by (rule_tac x=k in bexI, use k in auto)
  qed
qed

end
