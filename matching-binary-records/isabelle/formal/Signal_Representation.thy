theory Signal_Representation
  imports Countable_Records
begin

section \<open>Countably indexed signals implement all the tests\<close>

lemma zero_word: "0\<le>M \<Longrightarrow> weyl_le (\<lambda>_. False) M"
  by (rule weyl_mono[where M=0]) (rule eventually_exact, simp)

lemma sensor_cases:
  fixes s :: sensor
  obtains "s = width_row"
        | n L where "s = node_row n L"
        | n L where "s = cut_row n L"
        | n L where "s = price_row n L"
  by (cases s) (auto, metis prod.exhaust sum.exhaust)

context coded
begin

lemma emit [simp]:
 "encode x U (width_row,k) = placed W U k"
 "encode x U (node_row n L,k) = B.node_word U n (decode n (L,0)) k"
 "encode x U (cut_row n C,k) = B.cut_word x U n (cut_set n C) k"
 "encode x U (price_row n J,k) =
      (if set J \<subseteq> places F n then B.quote_word U n (set J) k else False)"
  by (simp_all add: encode_def)

lemma enough_cuts:
  assumes c: "\<And>v. (front n v \<in> D) = (front n v \<in> C)"
  shows "B.cut_word x U n D k = B.cut_word x U n C k"
  unfolding B.cut_word_def crosses_def comp_apply by (simp only: c)

lemma detect:
  assumes nn: "0\<le>M" and u: "B.legal U" and v: "B.legal V"
      and tests: "holds (encode x U) (encode y V) M"
  shows "B.record_bound x U y V UNIV M"
proof -
  have one: "weyl_le (\<lambda>k. encode x U (s,k) \<noteq> encode y V (s,k)) M" for s
    using tests unfolding holds_def by (rule spec)
  show ?thesis
  proof (unfold B.record_bound_def, intro conjI allI impI)
    show "weyl_le (\<lambda>k. placed W U k \<noteq> placed W V k) M"
      using one[of width_row] by (simp only: emit)
  next
    fix n t
    show "weyl_le (\<lambda>k. B.node_word U n t k \<noteq> B.node_word V n t k) M"
    proof (cases "t \<in> front n ` F")
      case True
      obtain z where name: "t = front n z" using True by auto
      show ?thesis using one[of "node_row n (map z [0..<n])"]
        by (simp only: emit name decode_front)
    next
      case False
      show ?thesis by (simp add: off_tree[OF u False] off_tree[OF v False] zero_word[OF nn])
    qed
  next
    fix n C
    obtain L where c: "\<And>v. (front n v \<in> cut_set n L) = (front n v \<in> C)"
      by (rule finite_labels[where n=n and C=C]) (rule that, assumption)
    show "weyl_le (\<lambda>k. B.cut_word x U n C k \<noteq> B.cut_word y V n C k) M"
      using one[of "cut_row n L"] by (simp only: emit enough_cuts[OF c])
  next
    fix n E
    assume "(n,E) \<in> UNIV" and fe: "finite E" and within: "E \<subseteq> places F n"
    obtain J where j: "set J = E" using finite_list[OF fe] by (elim exE) assumption
    show "weyl_le (\<lambda>k. B.quote_word U n E k \<noteq> B.quote_word V n E k) M"
      using one[of "price_row n J"] by (simp only: emit j if_P[OF within])
  qed
qed

lemma express:
  assumes nn: "0\<le>M" and rb: "B.record_bound x U y V UNIV M"
  shows "holds (encode x U) (encode y V) M"
proof (unfold holds_def, intro allI)
  fix s
  show "weyl_le (\<lambda>k. encode x U (s,k) \<noteq> encode y V (s,k)) M"
  proof (cases s rule: sensor_cases)
    case 1
    show ?thesis using rb unfolding 1 emit B.record_bound_def by blast
  next
    case (2 n L)
    show ?thesis using rb unfolding 2 emit B.record_bound_def by blast
  next
    case (3 n L)
    show ?thesis using rb unfolding 3 emit B.record_bound_def by blast
  next
    case (4 n L)
    show ?thesis
    proof (cases "set L \<subseteq> places F n")
      case True
      have q: "\<forall>n J. (n,J) \<in> UNIV \<longrightarrow> finite J \<longrightarrow> J \<subseteq> places F n \<longrightarrow>
         weyl_le (\<lambda>k. B.quote_word U n J k \<noteq> B.quote_word V n J k) M"
        using rb unfolding B.record_bound_def by blast
      have z: "weyl_le (\<lambda>k. B.quote_word U n (set L) k \<noteq> B.quote_word V n (set L) k) M"
        by (rule q[rule_format, OF UNIV_I finite_set True])
      show ?thesis unfolding 4 emit if_P[OF True] by (rule z)
    next
      case False
      show ?thesis by (simp add: 4 False zero_word[OF nn])
    qed
  qed
qed

end
end
