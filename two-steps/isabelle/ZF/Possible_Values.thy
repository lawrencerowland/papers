section \<open>Countably many possible ground values\<close>
theory Possible_Values imports Clique_Algebra
begin

text \<open>One row of the Boolean truth table for a function has disjoint
  entries. We count the nonzero labels without choosing one condition
  deciding each value. The index of the row can range over any set.\<close>

definition single_row :: "[i,i,i,i\<Rightarrow>i]\<Rightarrow>o" where
  "single_row(P,r,X,H) \<equiv> (\<forall>x\<in>X. H(x)\<in>regions(P,r)) \<and>
    (\<forall>x\<in>X. \<forall>y\<in>X. x\<noteq>y \<longrightarrow> H(x)\<inter>H(y)=0)"

definition possible :: "[i,i\<Rightarrow>i]\<Rightarrow>i" where
  "possible(X,H) \<equiv> {x\<in>X. H(x)\<noteq>0}"

lemma positives_overlap:
  assumes t: "together(positives(P,r),incl_order(positives(P,r)),A,B)"
  shows "A\<inter>B\<noteq>0"
proof -
  obtain v where v: "v\<in>positives(P,r)" and a: "v\<subseteq>A" and b: "v\<subseteq>B"
    using t unfolding together_def by (simp only: below_part, blast)
  show ?thesis using a b pos_live[OF v] by blast
qed

lemma different_outputs:
  assumes h: "single_row(P,r,X,H)" and x: "x\<in>X" and y: "y\<in>X" and t: "H(x)\<inter>H(y)\<noteq>0"
  shows "x=y"
  using h x y t unfolding single_row_def by blast

theorem count_possible:
  assumes c: "req_ccc(positives(P,r),incl_order(positives(P,r)))" and h: "single_row(P,r,X,H)"
  shows "possible(X,H) \<lesssim> nat"
proof -
  let ?C = "positives(P,r)"
  let ?J = "possible(X,H)"
  let ?F = "{H(x). x\<in>?J}"
  have i: "?F\<in>Pow(?C)" using h unfolding single_row_def possible_def positives_def by blast
  have g: "\<forall>A\<in>?F. \<forall>B\<in>?F. together(?C,incl_order(?C),A,B) \<longrightarrow> A=B"
  proof (intro ballI impI)
    fix A B assume a: "A\<in>?F" and b: "B\<in>?F" and t: "together(?C,incl_order(?C),A,B)"
    obtain x where x: "x\<in>X" and p: "A=H(x)" using a unfolding possible_def by blast
    obtain y where y: "y\<in>X" and q: "B=H(y)" using b unfolding possible_def by blast
    have s: "H(x)\<inter>H(y)\<noteq>0" by (subst sym[OF p], subst sym[OF q], rule positives_overlap[OF t])
    show "A=B" using different_outputs[OF h x y s] p q by simp
  qed
  have k: "?F \<lesssim> nat" by (rule mp[OF bspec[OF c[unfolded req_ccc_def] i] g])
  have f: "(\<lambda>x\<in>?J. H(x))\<in>?J->?F" by (rule lam_type, blast)
  have j: "(\<lambda>x\<in>?J. H(x))\<in>inj(?J,?F)"
  proof (unfold inj_def, intro CollectI[OF f] ballI impI)
    fix x y assume x: "x\<in>?J" and y: "y\<in>?J" and e: "(\<lambda>x\<in>?J. H(x))`x=(\<lambda>x\<in>?J. H(x))`y"
    have z: "H(x)=H(y)" using e by (simp only: beta[OF x] beta[OF y])
    have b: "H(x)\<inter>H(y)\<noteq>0" using y unfolding possible_def by (simp add: z)
    show "x=y" by (rule different_outputs[OF h x[unfolded possible_def, THEN CollectD1] y[unfolded possible_def, THEN CollectD1] b])
  qed
  show ?thesis by (rule lepoll_trans[OF _ k], unfold lepoll_def, use j in blast)
qed

theorem ground_cover:
  assumes c: "req_ccc(positives(P,r),incl_order(positives(P,r)))"
    and h: "\<And>i. i\<in>I \<Longrightarrow> single_row(P,r,X,\<lambda>x. A(i,x))"
  shows "\<exists>K\<in>I->Pow(X). \<forall>i\<in>I. (K`i \<lesssim> nat) \<and> (\<forall>x\<in>X. A(i,x)\<noteq>0 \<longleftrightarrow> x\<in>K`i)"
proof -
  let ?f = "\<lambda>i. possible(X,\<lambda>x. A(i,x))"
  have k: "(\<lambda>i\<in>I. ?f(i))\<in>I->Pow(X)" by (rule lam_type, unfold possible_def, blast)
  show ?thesis
  proof (rule bexI[OF _ k], intro ballI)
    fix i assume i: "i\<in>I"
    have l: "?f(i) \<lesssim> nat" by (rule count_possible[OF c h[OF i]])
    show "((\<lambda>j\<in>I. ?f(j))`i \<lesssim> nat) \<and> (\<forall>x\<in>X. A(i,x)\<noteq>0 \<longleftrightarrow> x\<in>(\<lambda>j\<in>I. ?f(j))`i)"
      by (simp only: beta[OF i], rule conjI[OF l], unfold possible_def, blast)
  qed
qed

end
