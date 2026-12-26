theory Code_Realises
  imports Code_Travel
begin

section \<open>The same word swaps the endpoints and restores every other represented site\<close>

context codebook
begin

lemma return_trip:
  assumes u: "(i,U)\<in>L" and a: "v\<notin>U" and b: "stride i (-1) v\<in>U"
  shows "trip i (slot i U) (represent v) = represent (stride i (-1) v)"
  by (simp only: trip_def comp_apply info_zero[of _ i] switch_start[OF u] a b
         backward_first backward_second simp_thms)

lemma idle_trip:
  assumes u: "(i,U)\<in>L" and a: "v\<notin>U" and b: "stride i (-1) v\<notin>U"
  shows "trip i (slot i U) (represent v) = represent v"
proof -
  have c: "stride i 1 (stride i (-1) v)=v" by (simp add: code_stride_add)
  show ?thesis
    by (simp only: trip_def comp_apply info_zero[of _ i] switch_start[OF u] a b
          backward_first forward_second simp_thms c)
qed

lemma word_action:
  assumes u: "(i,U)\<in>L"
  shows "trip i (slot i U) (represent v) = represent (flip_edges i U v)"
  by (cases "v\<in>U", simp add: flip_edges_def active_trip[OF u],
      cases "stride i (-1) v\<in>U")
     (auto simp: flip_edges_def return_trip[OF u] idle_trip[OF u])

lemma inside_simulation:
  assumes "g\<in>hops L"
  shows "\<exists>h\<in>built. \<forall>x. h (represent x) = represent (g x)"
proof -
  obtain i U where u: "(i,U)\<in>L" "g=flip_edges i U"
    using assms unfolding hops_def by auto
  show ?thesis by (rule bexI[where x="trip i (slot i U)"], intro allI,
    simp only: word_action[OF u(1)] u(2), rule trip_built)
qed

end

end
