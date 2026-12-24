theory Binary_Schedule
  imports Price_Words
begin

section \<open>Distances between actual records on a schedule of rows\<close>

locale schedule = priced_tree d pr T p l r w
    for d :: "'v \<Rightarrow> 'v \<Rightarrow> real" and pr :: "nat \<Rightarrow> 'v \<Rightarrow> 'w"
    and T :: "nat \<Rightarrow> 't set" and p :: "nat \<Rightarrow> 't \<Rightarrow> 't"
    and l r :: "nat \<Rightarrow> 't \<Rightarrow> 'w" and w :: "nat \<Rightarrow> 't \<Rightarrow> real" +
  fixes R :: "nat \<Rightarrow> 'a set" and g :: "nat \<Rightarrow> 'a \<Rightarrow> 't"
    and h :: "nat \<Rightarrow> 'a \<Rightarrow> nat" and W :: "nat \<Rightarrow> (nat \<times> 'a) option"
    and den :: "nat \<Rightarrow> nat" and a :: "nat \<Rightarrow> 't \<Rightarrow> nat"
  assumes projects: "\<And>n i. i \<in> R n \<Longrightarrow> g n i \<in> T n"
      and copies: "\<And>n t F. t \<in> T n \<Longrightarrow> finite F \<Longrightarrow> \<exists>i\<in>R n. i \<notin> F \<and> g n i=t"
      and den_pos: "\<And>n. 0 < den n"
      and exact: "\<And>n t. w n t = real (a n t) / real (den n)"
      and blocks: "contains_blocks R W"
      and gaps: "growing_gaps W"
      and indices: "\<And>n. inj_on (h n) (R n)"
begin

definition balances :: "'v \<Rightarrow> 'v \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> real \<Rightarrow> bool" where
  "balances x y D M \<longleftrightarrow>
     weyl_le (placed W D) M \<and>
     (\<forall>n t. weyl_le (\<lambda>k.
        parity_at (h n) {i\<in>D n. g n i=t} k \<noteq>
        parity_at (h (Suc n)) {j\<in>D (Suc n). p n (g (Suc n) j)=t} k) M) \<and>
     (\<forall>n U. weyl_le (\<lambda>k.
        parity_at (h n) (crosses (D n) (l n \<circ> g n) (r n \<circ> g n) U) k \<noteq>
        ((pr n x \<in> U) \<noteq> (pr n y \<in> U))) M)"

definition charges_le :: "(nat \<Rightarrow> 'a set) \<Rightarrow> (nat \<times> 'a set) set \<Rightarrow> real \<Rightarrow> bool" where
  "charges_le D A M \<longleftrightarrow> (\<forall>n F. (n,F) \<in> A \<longrightarrow> finite F \<longrightarrow> F \<subseteq> R n \<longrightarrow>
       weyl_le (price_word (den n) (a n \<circ> g n) F (D n)) M)"

definition audit :: "'v \<Rightarrow> 'v \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> real \<Rightarrow> bool" where
  "audit x y D M \<longleftrightarrow> balances x y D M \<and> charges_le D UNIV M"

theorem no_shortcut:
  assumes legal: "\<And>n. D n \<subseteq> R n" and check: "audit x y D M"
      and unit: "d x y \<le> 1"
  shows "d x y \<le> M"
proof (cases "M < 1")
  case False
  show ?thesis using unit False by simp
next
  case True
  let ?rows = "\<lambda>n F. price_word (den n) (a n \<circ> g n) F (D n)"
  have bal: "balances x y D M" and pay: "charges_le D UNIV M"
    using check unfolding audit_def by auto
  show ?thesis
  proof (rule ledger_bound[where D=D and R=R and g=g and h=h and wide="placed W D"
       and den=den and a=a and rows="?rows"])
    show "\<And>n. D n \<subseteq> R n" by (rule legal)
    show "\<And>n i. i \<in> R n \<Longrightarrow> g n i \<in> T n" by (rule projects)
    show "\<And>n. 0 < den n" by (rule den_pos)
    show "\<And>n t. w n t = real (a n t) / real (den n)" by (rule exact)
    show "\<And>n F. finite F \<Longrightarrow> F \<subseteq> R n \<Longrightarrow>
         row_spec (den n) (a n \<circ> g n) (D n) F (?rows n F)"
      by (rule price_word_correct)
    show "\<And>n F. finite F \<Longrightarrow> F \<subseteq> D n \<Longrightarrow> \<exists>s. \<forall>j<card F. placed W D (s+j)"
      by (rule full_window[OF blocks legal])
    show "M<1" by (rule True)
    show "weyl_le (placed W D) M" using bal unfolding balances_def by blast
    show "\<And>n t. weyl_le (\<lambda>k.
        parity_at (h n) {i\<in>D n. g n i=t} k \<noteq>
        parity_at (h (Suc n)) {j\<in>D (Suc n). p n (g (Suc n) j)=t} k) M"
      using bal unfolding balances_def by blast
    show "\<And>n U. weyl_le (\<lambda>k.
        parity_at (h n) (crosses (D n) (l n \<circ> g n) (r n \<circ> g n) U) k \<noteq>
        ((pr n x \<in> U) \<noteq> (pr n y \<in> U))) M"
      using bal unfolding balances_def by blast
    show "\<And>n F. finite F \<Longrightarrow> F \<subseteq> R n \<Longrightarrow> weyl_le (?rows n F) M"
      using pay unfolding charges_le_def by blast
  qed
qed

end
end
