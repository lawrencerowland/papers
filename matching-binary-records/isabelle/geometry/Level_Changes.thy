theory Level_Changes
  imports Reading_Map
begin

section \<open>Moving the entire tree one level at a time\<close>

definition modify :: "(nat \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "modify A xs = map (\<lambda>i. A i (xs ! i)) [0..<length xs]"

lemma size_modify [simp]: "length (modify A xs) = length xs" by (simp add: modify_def)
lemma nth_modify: "i < length xs \<Longrightarrow> modify A xs ! i = A i (xs ! i)"
  by (simp add: modify_def nth_map)

lemma take_modify: "take n (modify A xs) = modify A (take n xs)"
proof (rule nth_equalityI)
  show "length (take n (modify A xs)) = length (modify A (take n xs))" by simp
  show "\<And>i. i < length (take n (modify A xs)) \<Longrightarrow>
     take n (modify A xs) ! i = modify A (take n xs) ! i" by (simp add: nth_modify nth_take)
qed

locale toggles =
  fixes A :: "nat \<Rightarrow> 'a \<Rightarrow> 'a"
  assumes involute: "\<And>n u. A n (A n u) = u"
begin

lemma modify_twice [simp]: "modify A (modify A xs) = xs"
  by (rule nth_equalityI) (simp_all add: nth_modify involute)

lemma same_list [simp]: "modify A xs = modify A ys \<longleftrightarrow> xs = ys"
  by (metis modify_twice)

lemma same_nesting [simp]: "nested (modify A xs) (modify A ys) = nested xs ys"
  by (simp add: nested_def take_modify)

definition extend :: "'a room \<Rightarrow> 'a room" where
  "extend = map_sum id (modify A)"

lemma extend_simps [simp]: "extend (Inl i) = Inl i" "extend (Inr u) = Inr (modify A u)"
  by (simp_all add: extend_def)

lemma extend_inverse [simp]: "extend (extend r) = r" by (cases r) simp_all

lemma good_table:
  assumes bd: "0 \<le> t" and read: "\<And>u i. abs (F u i - G (modify A u) i) \<le> t"
  shows "close_table F G extend t"
proof -
  have step: "abs (link F i u - link G i (modify A u)) \<le> 2*t" for i u
    using read[of u "(i-2) div 2"] bd unfolding link_def size_modify
    by (auto split: if_splits; linarith)
  show ?thesis unfolding close_table_def
  proof (intro allI)
    fix u v
    show "abs (table F u v - table G (extend u) (extend v)) \<le> 2*t"
      using bd by (cases u; cases v; simp add: step)
  qed
qed

end
end
