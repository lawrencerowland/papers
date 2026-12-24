theory Bounded_Levels
  imports Parity_Boundary
begin

section \<open>From bounded levels to finitely many infinite paths\<close>

lemma bounded_stable:
  fixes f :: "nat \<Rightarrow> nat"
  assumes grow: "\<And>n. f n \<le> f (Suc n)" and cap: "\<And>n. f n \<le> B"
  obtains N where "\<And>k. f (N+k) = f N"
proof -
  have "range f \<subseteq> {..B}" using cap by auto
  then have fin: "finite (range f)" by (rule finite_subset) simp
  have "Max (range f) \<in> range f" by (rule Max_in[OF fin]) simp
  then obtain N where m: "f N = Max (range f)" by auto
  have "f (N+k) = f N" for k
  proof (induction k)
    case 0
    then show ?case by simp
  next
    case (Suc k)
    have "f (N+Suc k) \<le> f N" using Max_ge[OF fin, of "f (N+Suc k)"] m by simp
    then show ?case using Suc grow[of "N+k"] by simp
  qed
  then show ?thesis by (rule that)
qed

lemma no_births:
  assumes fin: "finite B" and covers: "A \<subseteq> f ` B"
      and sz: "card A = card B"
  shows "bij_betw f B A"
proof -
  have cnt: "card (f ` B) \<le> card B" by (rule card_image_le[OF fin])
  have eq: "A = f ` B" by (rule card_seteq[OF _ covers]) (use fin sz cnt in auto)
  have "inj_on f B" by (rule eq_card_imp_inj_on[OF fin]) (use eq sz in simp)
  then show ?thesis using eq by (simp add: bij_betw_def)
qed

definition follows :: "(nat \<Rightarrow> 't set) \<Rightarrow> (nat \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 't) \<Rightarrow> bool"
where
  "follows T p N b \<longleftrightarrow> (\<forall>k. b k \<in> T (N+k) \<and> p (N+k) (b (Suc k)) = b k)"

lemma finite_threads:
  fixes S :: "nat \<Rightarrow> 't set" and p :: "nat \<Rightarrow> 't \<Rightarrow> 't"
  assumes fin: "\<And>n. finite (S n)" and cap: "\<And>n. card (S n) \<le> B"
      and cover: "\<And>n. S n \<subseteq> p n ` S (Suc n)"
  obtains N h where "\<And>k. bij_betw (h k) (S N) (S (N+k))"
       "\<And>i. i \<in> S N \<Longrightarrow> follows S p N (\<lambda>k. h k i)"
proof -
  have mono: "card (S n) \<le> card (S (Suc n))" for n
    by (rule order_trans[OF card_mono[OF _ cover] card_image_le[OF fin]]) (simp add: fin)
  obtain N where stable: "\<And>k. card (S (N+k)) = card (S N)"
    by (rule bounded_stable[where f="\<lambda>n. card (S n)" and B=B, OF mono cap]) blast
  have step: "bij_betw (p (N+k)) (S (N+Suc k)) (S (N+k))" for k
    by (rule no_births) (use fin cover[of "N+k"] stable[of k] stable[of "Suc k"] in auto)
  let ?next = "\<lambda>k. the_inv_into (S (N+Suc k)) (p (N+k))"
  define h where "h = rec_nat (id :: 't \<Rightarrow> 't) (\<lambda>k g. ?next k \<circ> g)"
  have init: "h 0 = id" by (simp add: h_def)
  have rec: "h (Suc k) = ?next k \<circ> h k" for k by (simp add: h_def)
  have bij: "bij_betw (h k) (S N) (S (N+k))" for k
  proof (induction k)
    case 0
    then show ?case by (simp add: init bij_betw_def)
  next
    case (Suc k)
    then show ?case unfolding rec
      by (rule bij_betw_trans) (rule bij_betw_the_inv_into[OF step])
  qed
  have path: "follows S p N (\<lambda>k. h k i)" if i: "i \<in> S N" for i
  proof -
    have mem: "h k i \<in> S (N+k)" for k using bij[of k] i unfolding bij_betw_def by auto
    have par: "p (N+k) (h (Suc k) i) = h k i" for k
      unfolding rec comp_apply by (rule f_the_inv_into_f_bij_betw[OF step mem])
    show ?thesis by (simp add: follows_def mem par)
  qed
  show ?thesis by (rule that[OF bij path])
qed

end
