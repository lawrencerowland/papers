theory Separated_Blocks
  imports Exact_Matching "HOL-Library.Countable"
begin

section \<open>A schedule of separated finite words\<close>

primrec offset :: "(nat \<Rightarrow> 'a list) \<Rightarrow> nat \<Rightarrow> nat" where
  "offset L 0 = 0"
| "offset L (Suc n) = offset L n + length (L n) + Suc n"

lemma successive: "a < b \<Longrightarrow> offset L a + length (L a) + Suc a \<le> offset L b"
proof -
  assume lt: "a < b"
  have "offset L (Suc a) \<le> offset L b" by (rule lift_Suc_mono_le[where f="offset L"]) (simp, use lt in simp)
  then show ?thesis by simp
qed

definition occupied :: "(nat \<Rightarrow> 'a list) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "occupied L k i \<longleftrightarrow> offset L i \<le> k \<and> k < offset L i + length (L i)"

lemma block_far:
  assumes a: "occupied L x i" and b: "occupied L y j" and lt: "i < j"
  shows "x + Suc i < y"
  using a b successive[OF lt, of L] unfolding occupied_def by arith

lemma block_unique:
  assumes "occupied L k i" and "occupied L k j"
  shows "i = j"
proof (cases i j rule: linorder_cases)
  case less
  then show ?thesis using block_far[OF assms less] by simp
next
  case greater
  then show ?thesis using block_far[OF assms(2,1) greater] by simp
qed simp

definition layout :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> 'a list) \<Rightarrow> nat \<Rightarrow> (nat \<times> 'a) option" where
  "layout tag L k =
     (if \<exists>i. occupied L k i then
       (let i = (THE i. occupied L k i) in Some (tag i, (L i) ! (k - offset L i)))
      else None)"

lemma inside:
  assumes ok: "occupied L k i"
  shows "layout tag L k = Some (tag i, (L i) ! (k - offset L i))"
proof -
  have u: "(THE j. occupied L k j) = i"
    by (rule the_equality[where P="occupied L k", OF ok]) (rule block_unique[OF _ ok])
  have yes: "\<exists>j. occupied L k j" using ok by auto
  show ?thesis by (simp add: layout_def u yes)
qed

lemma window_occupied:
  assumes spot: "layout tag L k = Some (n,t)"
  obtains i where "occupied L k i" "tag i = n" "(L i) ! (k - offset L i) = t"
proof -
  obtain i where mem: "occupied L k i"
    using spot unfolding layout_def by (auto split: if_splits)
  show ?thesis using spot inside[OF mem, of tag] by (intro that[OF mem]) simp_all
qed

lemma far_in_tail:
  assumes at: "occupied L (s+u) i" and beyond: "offset L m \<le> s"
  shows "m \<le> i"
proof (rule ccontr)
  assume "\<not> m \<le> i"
  then have "i<m" by simp
  then show False using successive[of i m L] beyond at unfolding occupied_def by arith
qed

lemma far_same:
  assumes a: "occupied L (s+u) i" and b: "occupied L (s+v) j"
      and tail: "offset L m \<le> s" and ul: "u<m" and vl: "v<m"
  shows "i=j"
proof (cases i j rule: linorder_cases)
  case less
  show ?thesis using block_far[OF a b less] far_in_tail[OF a tail] vl by arith
next
  case greater
  show ?thesis using block_far[OF b a greater] far_in_tail[OF b tail] ul by arith
qed simp

lemma layout_gaps:
  assumes dist: "\<And>j. distinct (L j)"
  shows "growing_gaps (layout tag L)"
proof (unfold growing_gaps_def, intro allI)
  fix m
  show "\<exists>K. \<forall>s\<ge>K. \<forall>j<m. \<forall>k<m. \<forall>n i n' i'.
      layout tag L (s+j) = Some (n,i) \<longrightarrow> layout tag L (s+k) = Some (n',i') \<longrightarrow>
      n = n' \<and> (i = i' \<longrightarrow> j = k)"
  proof (rule exI[of _ "offset L m"], intro allI impI)
    fix s j k n i n' i'
    assume s: "offset L m \<le> s" and j: "j<m" and k: "k<m"
       and x: "layout tag L (s+j) = Some (n,i)"
       and y: "layout tag L (s+k) = Some (n',i')"
    obtain a where u: "occupied L (s+j) a" "tag a = n" "L a ! (s+j-offset L a) = i"
      by (rule window_occupied[OF x]) (rule that, assumption+)
    obtain b where v: "occupied L (s+k) b" "tag b = n'" "L b ! (s+k-offset L b) = i'"
      by (rule window_occupied[OF y]) (rule that, assumption+)
    have same: "b = a" by (rule far_same[OF v(1) u(1) s k j])
    have z: "occupied L (s+k) a" "tag a = n'" "L a ! (s+k-offset L a) = i'"
      using v unfolding same by auto
    have "j = k" if eq: "i=i'"
    proof -
      have inj: "s+j-offset L a = s+k-offset L a"
        by (rule nth_eq_iff_index_eq[OF dist[of a], THEN iffD1])
           (use u z eq in \<open>auto simp: occupied_def\<close>)
      show ?thesis using inj u(1) z(1) unfolding occupied_def by arith
    qed
    then show "n = n' \<and> (i = i' \<longrightarrow> j = k)" using u(2) z(2) by auto
  qed
qed

lemma separated_layout:
  fixes R :: "nat \<Rightarrow> 'a::countable set"
  shows "\<exists>W. contains_blocks R W \<and> growing_gaps W"
proof -
  let ?enum = "from_nat :: nat \<Rightarrow> nat \<times> 'a list"
  let ?tag = "\<lambda>j. fst (?enum j)"
  let ?L = "\<lambda>j. remdups (snd (?enum j))"
  let ?W = "layout ?tag ?L"
  have gs: "growing_gaps ?W" by (rule layout_gaps) simp
  have cb: "contains_blocks R ?W"
  proof (unfold contains_blocks_def, intro allI impI)
    fix n F
    assume f: "finite F" and "F \<subseteq> R n"
    obtain xs where xs: "set xs = F" "distinct xs"
      using finite_distinct_list[OF f] by blast
    let ?i = "to_nat (n,xs)"
    have name: "?tag ?i = n" and at: "?L ?i = xs" using xs by simp_all
    have len: "length xs = card F" using xs distinct_card[OF xs(2)] by simp
    show "\<exists>s. \<forall>j<card F. \<exists>i\<in>F. ?W (s+j) = Some (n,i)"
    proof (rule exI[of _ "offset ?L ?i"], intro allI impI)
      fix j
      assume j: "j < card F"
      have here: "occupied ?L (offset ?L ?i + j) ?i"
        using j unfolding occupied_def by (simp only: at len le_add1 add_less_cancel_left)
      have "xs ! j \<in> F" using xs len j by auto
      then show "\<exists>i\<in>F. ?W (offset ?L ?i + j) = Some (n,i)"
        by (rule bexI[of _ "xs ! j", rotated]) (simp only: inside[OF here] at name, simp)
    qed
  qed
  show ?thesis by (rule exI[of _ ?W]) (rule conjI[OF cb gs])
qed

end

