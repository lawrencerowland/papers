theory Reading_Map
  imports Anchor_Rigidity
begin

section \<open>Recover one branch from a small-distortion correspondence\<close>

context small_map
begin

lemma sends_data:
  "\<exists>v. f (Inr u) = Inr v"
proof (cases "f (Inr u)")
  case (Inl i)
  have "f (Inr u) = f (Inl i)" by (simp add: Inl)
  then have "Inr u = Inl i" by (rule injD[OF embedding])
  then show ?thesis by simp
next
  case (Inr v)
  then show ?thesis by auto
qed

definition on_data :: "'a list \<Rightarrow> 'a list" where
  "on_data u = (THE v. f (Inr u) = Inr v)"

lemma data [simp]: "f (Inr u) = Inr (on_data u)"
proof -
  obtain v where eq: "f (Inr u) = Inr v" using sends_data by blast
  have "on_data u=v" unfolding on_data_def by (rule the_equality) (simp_all add: eq)
  then show ?thesis by (simp add: eq)
qed

lemma level [simp]: "length (on_data u) = length u"
proof -
  have e: "abs (36 - link G (2*length u+1) (on_data u)) < 2"
    using error[of "Inl (2*length u+1)" "Inr u"] by (simp only: anchors data table.simps mark_size)
  show ?thesis using e by (auto simp: link_def split: if_splits)
qed

lemma read_values:
  "abs (F u i - G (on_data u) i) \<le> t"
proof -
  have "abs (40+2*F u i - (40+2*G (on_data u) i)) \<le> 2*t"
    using estimate[of "Inl (2*i+2)" "Inr u"] by (simp only: anchors data table.simps mark_read)
  then show ?thesis by linarith
qed

lemma preserves:
  assumes ne: "u \<noteq> v" and rel: "nested u v"
  shows "nested (on_data u) (on_data v)"
  using error[of "Inr u" "Inr v"] ne rel by (auto split: if_splits)

lemma preserves_take:
  assumes len: "length u \<le> length v" and sub: "take (length u) v = u"
  shows "take (length u) (on_data v) = on_data u"
proof (cases "length u = length v")
  case True
  then have "u=v" using sub by simp
  then show ?thesis by (simp add: take_all_iff)
next
  case False
  have ne: "u\<noteq>v" using False by auto
  have nested: "nested (on_data u) (on_data v)"
    by (rule preserves[OF ne]) (simp add: nested_def sub)
  have no: "take (length (on_data v)) (on_data u) \<noteq> on_data v"
  proof
    assume eq: "take (length (on_data v)) (on_data u) = on_data v"
    have "length (take (length (on_data v)) (on_data u)) = length (on_data v)"
      by (rule arg_cong[OF eq])
    then show False using len False by (simp add: min_def)
  qed
  show ?thesis using nested no by (auto simp: nested_def)
qed

theorem extract_branch:
  fixes z :: "'a"
  obtains H where "\<And>m. on_data (replicate m z) = map H [0..<m]"
proof -
  let ?U = "\<lambda>m. on_data (replicate m z)"
  let ?H = "\<lambda>i. ?U (Suc i) ! i"
  have seg: "take j (?U m) = ?U j" if "j \<le> m" for j m
    using preserves_take[where u="replicate j z" and v="replicate m z"] that
    by (simp add: take_replicate)
  have match: "?U m = map ?H [0..<m]" for m
  proof (rule nth_equalityI)
    show "length (?U m) = length (map ?H [0..<m])" by simp
    fix i assume i: "i < length (?U m)"
    then have lt: "i<m" by simp
    have "?U m ! i = (take (Suc i) (?U m)) ! i" by simp
    also have "\<dots> = ?U (Suc i) ! i" by (rule arg_cong[where f="\<lambda>u. u ! i"], rule seg, rule Suc_leI[OF lt])
    also have "\<dots> = map ?H [0..<m] ! i" by (simp add: nth_map lt)
    finally show "?U m ! i = map ?H [0..<m] ! i" .
  qed
  show ?thesis by (rule that[OF match])
qed

end
end
