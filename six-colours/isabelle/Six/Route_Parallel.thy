theory Route_Parallel
  imports Route_Steps
begin

section \<open>Parallel transpositions with widely separated starting points\<close>

lemma route_same:
  assumes e: "\<And>x. x\<in>K \<Longrightarrow> a x=b x"
  shows "routable_pairs K a b"
  by (simp only: routable_pairs_def, rule exI[of _ id], rule conjI[OF routed_id])
     (simp add: swaps_at_def e)

lemma route_parallel:
  assumes cl: "route_clear K a R" and eq: "route_delta K a b d"
    and bd: "\<And>i. abs (d i)<R" and ok: "a ` K\<subseteq>oct" "b ` K\<subseteq>oct"
  shows "routable_pairs K a b"
  using cl eq bd ok(1)
proof (induction d arbitrary: a rule: measure_induct_rule[where f=route_size])
  case (less d)
  note c=less.prems(1) and e=less.prems(2) and l=less.prems(3) and u=less.prems(4)
  show ?case
  proof (cases "d=(\<lambda>_. 0)")
    case True
    show ?thesis
      by (rule route_same, rule ext)
         (use e True in \<open>auto simp: route_delta_def\<close>)
  next
    case False
    note dn = False
    then obtain i where i: "d i\<noteq>0" by (auto simp: fun_eq_iff)
    obtain r where r: "r=1 \<or> r= -1" "abs (d i-r)<abs (d i)" "d i<0 \<longrightarrow> r= -1" "0<d i \<longrightarrow> r=1"
      by (rule route_sign[OF i]) (rule that, assumption+)
    let ?w = "\<lambda>x. stride i r (a x)"
    let ?f = "route_offset i r"
    let ?t = "\<lambda>j. d j-?f j"
    have nz: "?f \<noteq> (\<lambda>_. 0)" using r(1) by (auto simp: fun_eq_iff route_offset_def)
    have gap: "1<R" using l[of i] i by linarith
    have lt: "abs (?f j)<R" for j by (use r(1) gap in \<open>auto simp: route_offset_def\<close>)
    have bt: "abs (?t j)<R" for j
      using r(2) l[of j] by (cases "j=i") (auto simp: route_offset_def)
    have fw: "route_delta K a ?w ?f" by (auto simp: route_delta_def route_stride route_offset_def)
    have bw: "route_delta K ?w b ?t"
    proof (unfold route_delta_def, intro ballI allI)
      fix x j assume x: "x\<in>K"
      show "b x j - stride i r (a x) j = d j - ?f j"
        using route_deltaD[OF e x,of j] by (cases "j=i") (auto simp: route_stride route_offset_def)
    qed
    have wo: "?w ` K \<subseteq> oct"
    proof (rule image_subsetI, unfold oct_def, rule CollectI, intro allI)
      fix x j assume x: "x\<in>K"
      have a: "0\<le>a x j" using subsetD[OF u imageI[OF x]] unfolding oct_def by simp
      have b: "0\<le>b x j" using subsetD[OF ok(2) imageI[OF x]] unfolding oct_def by simp
      show "0\<le>stride i r (a x) j"
        using a b route_deltaD[OF e x,of j] i r(1,4)
        by (cases "j=i") (auto simp: route_stride)
    qed
    have dis: "a ` K \<inter> ?w ` K={}" by (rule route_disjoint[OF c fw nz], rule lt)
    have s: "routable_pairs K a ?w"
      by (rule route_single[OF r(1) _ dis u wo,where i=i]) simp
    show ?thesis
    proof (cases "?t=(\<lambda>_. 0)")
      case True
      have aa: "b x = ?w x" if x: "x\<in>K" for x
      proof (rule ext)
        fix j show "b x j = ?w x j" using route_deltaD[OF bw x,of j] fun_cong[OF True,of j] by simp
      qed
      have "swaps_at K a b g" if H: "swaps_at K a ?w g" for g
      proof -
        have im: "b ` K = ?w ` K" by (rule image_cong[OF refl], rule aa, assumption)
        show ?thesis unfolding swaps_at_def im using H unfolding swaps_at_def by (auto simp: aa)
      qed
      then show ?thesis using s unfolding routable_pairs_def by blast
    next
      case False
      have nextc: "route_clear K ?w R" by (rule clear_step[OF c])
      have m: "route_size ?t<route_size d" by (rule route_size_less[where d=d and i=i and r=r,OF r(2)])
      have t: "routable_pairs K ?w b" by (rule less.IH[OF m nextc bw _ wo], rule bt)
      show ?thesis by (rule pairs_extend[OF s t dis], rule route_disjoint[OF c e dn], rule l,
        rule route_disjoint[OF nextc bw False], rule bt)
    qed
  qed
qed

end
