section \<open>Exactly what passing to the Boolean completion preserves\<close>
theory Centred_Completion imports Region_Tools
begin

text \<open>Conditions need not be separative. The requests need be neither
  dense nor countable. A Boolean filter here contains the top, is
  upward closed in the positive algebra and is closed under meets.\<close>

definition centred_in :: "[i,i,i]\<Rightarrow>o" where
  "centred_in(P,r,C) \<equiv> C\<subseteq>P \<and> (\<forall>s\<in>Fin(C). \<exists>p\<in>P. \<forall>q\<in>s. \<langle>p,q\<rangle>\<in>r)"

definition positive_filter :: "[i,i,i]\<Rightarrow>o" where
  "positive_filter(P,r,F) \<equiv> F\<subseteq>positives(P,r) \<and> P\<in>F \<and>
     (\<forall>A\<in>F. \<forall>B\<in>positives(P,r). A\<subseteq>B \<longrightarrow> B\<in>F) \<and> (\<forall>A\<in>F. \<forall>B\<in>F. A\<inter>B\<in>F)"

definition trace_of :: "[i,i,i]\<Rightarrow>i" where
  "trace_of(P,r,F) \<equiv> {p\<in>P. principal_part(P,r,p)\<in>F}"

definition generated_by :: "[i,i,i]\<Rightarrow>i" where
  "generated_by(P,r,C) \<equiv> {A\<in>positives(P,r). \<exists>s\<in>Fin(C). \<forall>p\<in>P. (\<forall>q\<in>s. \<langle>p,q\<rangle>\<in>r) \<longrightarrow> p\<in>A}"

lemma generate_meet:
  assumes c: "centred_in(P,r,C)" and z: "A\<in>generated_by(P,r,C)" "B\<in>generated_by(P,r,C)"
  shows "A\<inter>B\<in>generated_by(P,r,C)"
proof -
  obtain s where s: "s\<in>Fin(C)" "\<forall>p\<in>P. (\<forall>q\<in>s. \<langle>p,q\<rangle>\<in>r) \<longrightarrow> p\<in>A"
    using z(1) unfolding generated_by_def by blast
  obtain t where t: "t\<in>Fin(C)" "\<forall>p\<in>P. (\<forall>q\<in>t. \<langle>p,q\<rangle>\<in>r) \<longrightarrow> p\<in>B"
    using z(2) unfolding generated_by_def by blast
  have w: "s\<union>t\<in>Fin(C)" by (rule Fin_UnI[OF s(1) t(1)])
  have j: "\<forall>p\<in>P. (\<forall>q\<in>s\<union>t. \<langle>p,q\<rangle>\<in>r) \<longrightarrow> p\<in>A\<inter>B" using s(2) t(2) by blast
  obtain p where p: "p\<in>P" "\<forall>q\<in>s\<union>t. \<langle>p,q\<rangle>\<in>r"
    using bspec[OF conjunct2[OF c[unfolded centred_in_def]] w] by blast
  have h: "p\<in>A\<inter>B" by (rule mp[OF bspec[OF j p(1)] p(2)])
  have a: "A\<in>regions(P,r)" and b: "B\<in>regions(P,r)" using z unfolding generated_by_def positives_def by blast+
  have i: "A\<inter>B\<in>positives(P,r)" by (unfold pos_iff, rule conjI[OF meet_region[OF a b] not_emptyI[OF h]])
  show ?thesis by (unfold generated_by_def, rule CollectI[OF i], rule bexI[OF _ w], rule j)
qed

lemma generate_filter:
  assumes o: "request_order(P,r)" and c: "centred_in(P,r,C)"
  shows "positive_filter(P,r,generated_by(P,r,C))"
proof -
  let ?F = "generated_by(P,r,C)"
  have a: "?F\<subseteq>positives(P,r)" unfolding generated_by_def by blast
  have v: "P\<in>positives(P,r)" by (unfold pos_iff, rule conjI[OF top_region conjunct1[OF o[unfolded request_order_def]]])
  have b: "P\<in>?F" by (unfold generated_by_def, rule CollectI[OF v], rule bexI[where x=0], simp_all)
  have u: "\<forall>A\<in>?F. \<forall>B\<in>positives(P,r). A\<subseteq>B \<longrightarrow> B\<in>?F" unfolding generated_by_def by blast
  show ?thesis by (unfold positive_filter_def, rule conjI[OF a conjI[OF b conjI[OF u]]],
     intro ballI, rule generate_meet[OF c], assumption+)
qed

lemma generate_extends:
  assumes o: "request_order(P,r)" and c: "centred_in(P,r,C)"
  shows "C\<subseteq>trace_of(P,r,generated_by(P,r,C))"
proof
  fix x assume x: "x\<in>C"
  have p: "x\<in>P" by (rule subsetD[OF conjunct1[OF c[unfolded centred_in_def]] x])
  have k: "principal_part(P,r,x)\<in>positives(P,r)" by (rule principal_positive[OF p])
  have z: "{x}\<in>Fin(C)" by (simp add: x)
  show "x\<in>trace_of(P,r,generated_by(P,r,C))"
  proof (unfold trace_of_def, rule CollectI[OF p], unfold generated_by_def, rule CollectI[OF k],
         rule bexI[OF _ z], intro ballI impI)
    fix y assume y: "y\<in>P" and j: "\<forall>q\<in>{x}. \<langle>y,q\<rangle>\<in>r"
    have l: "\<langle>y,x\<rangle>\<in>r" using j by simp
    show "y\<in>principal_part(P,r,x)" by (rule region_down[OF o pos_region[OF k] y l principal_here[OF p]])
  qed
qed

lemma above_base:
  assumes o: "request_order(P,r)" and x: "x\<in>P" and z: "z\<in>principal_part(P,r,x)"
  shows "together(P,r,z,x)"
proof -
  have p: "z\<in>P" by (rule subsetD[OF pos_sub[OF principal_positive[OF x]] z])
  show ?thesis by (rule overlap_parts[OF o p x principal_here[OF p] z])
qed

lemma trace_refinement:
  assumes o: "request_order(P,r)" and f: "positive_filter(P,r,F)" and s: "s\<in>Fin(trace_of(P,r,F))"
  shows "\<forall>A\<in>F. \<exists>p\<in>A. \<forall>x\<in>s. \<langle>p,x\<rangle>\<in>r"
using s proof (induct rule: Fin_induct)
  case 0
  show ?case
  proof (rule ballI)
    fix A assume a: "A\<in>F"
    have e: "A\<noteq>0" by (rule pos_live[OF subsetD[OF conjunct1[OF f[unfolded positive_filter_def]] a]])
    show "\<exists>p\<in>A. \<forall>x\<in>0. \<langle>p,x\<rangle>\<in>r" using e by blast
  qed
next
  case (cons x s)
  show ?case
  proof (rule ballI)
    fix A assume a: "A\<in>F"
    have x: "x\<in>P" and y: "principal_part(P,r,x)\<in>F" using cons.hyps(1) unfolding trace_of_def by blast+
    have b: "A\<inter>principal_part(P,r,x)\<in>F" using a y f unfolding positive_filter_def by blast
    obtain p where p: "p\<in>A" "p\<in>principal_part(P,r,x)" and k: "\<forall>v\<in>s. \<langle>p,v\<rangle>\<in>r"
      using bspec[OF cons.hyps(4) b] by blast
    obtain q where q: "q\<in>P" "\<langle>q,p\<rangle>\<in>r" "\<langle>q,x\<rangle>\<in>r"
      using above_base[OF o x p(2)] unfolding together_def by blast
    have i: "A\<in>positives(P,r)" by (rule subsetD[OF conjunct1[OF f[unfolded positive_filter_def]] a])
    have j: "q\<in>A" by (rule region_down[OF o pos_region[OF i] q(1,2) p(1)])
    have e: "p\<in>P" by (rule subsetD[OF pos_sub[OF i] p(1)])
    have w: "s\<subseteq>P" using FinD[OF cons.hyps(2)] unfolding trace_of_def by blast
    have z: "\<forall>v\<in>s. \<langle>q,v\<rangle>\<in>r"
      by (rule ballI, rule req_trans[OF o q(1) e _ q(2)], erule subsetD[OF w], erule bspec[OF k])
    show "\<exists>p\<in>A. \<forall>v\<in>cons(x,s). \<langle>p,v\<rangle>\<in>r"
      by (rule bexI[OF _ j], use q(3) z in blast)
  qed
qed

theorem centred_trace:
  assumes o: "request_order(P,r)" and f: "positive_filter(P,r,F)"
  shows "centred_in(P,r,trace_of(P,r,F))"
proof -
  have p: "P\<in>F" using f unfolding positive_filter_def by blast
  have i: "trace_of(P,r,F)\<subseteq>P" unfolding trace_of_def by blast
  show ?thesis by (unfold centred_in_def, rule conjI[OF i], intro ballI, rule bspec[OF trace_refinement[OF o f] p], assumption)
qed

theorem centred_iff_images:
  assumes o: "request_order(P,r)" and t: "D\<subseteq>Pow(P)"
  shows "(\<exists>C. centred_in(P,r,C) \<and> (\<forall>H\<in>D. \<exists>x\<in>H. x\<in>C)) \<longleftrightarrow>
     (\<exists>F. positive_filter(P,r,F) \<and> (\<forall>H\<in>D. \<exists>x\<in>H. principal_part(P,r,x)\<in>F))"
proof
  assume h: "\<exists>C. centred_in(P,r,C) \<and> (\<forall>H\<in>D. \<exists>x\<in>H. x\<in>C)"
  obtain C where c: "centred_in(P,r,C)" "\<forall>H\<in>D. \<exists>x\<in>H. x\<in>C" using h by blast
  have e: "C\<subseteq>trace_of(P,r,generated_by(P,r,C))" by (rule generate_extends[OF o c(1)])
  show "\<exists>F. positive_filter(P,r,F) \<and> (\<forall>H\<in>D. \<exists>x\<in>H. principal_part(P,r,x)\<in>F)"
  proof (rule exI, rule conjI[OF generate_filter[OF o c(1)]], rule ballI)
    fix H assume j: "H\<in>D"
    obtain x where x: "x\<in>H" "x\<in>C" using bspec[OF c(2) j] by blast
    have p: "x\<in>trace_of(P,r,generated_by(P,r,C))" by (rule subsetD[OF e x(2)])
    show "\<exists>x\<in>H. principal_part(P,r,x)\<in>generated_by(P,r,C)"
      by (rule bexI[OF _ x(1)], use p in \<open>unfold trace_of_def, blast\<close>)
  qed
next
  assume h: "\<exists>F. positive_filter(P,r,F) \<and> (\<forall>H\<in>D. \<exists>x\<in>H. principal_part(P,r,x)\<in>F)"
  obtain F where f: "positive_filter(P,r,F)" "\<forall>H\<in>D. \<exists>x\<in>H. principal_part(P,r,x)\<in>F" using h by blast
  show "\<exists>C. centred_in(P,r,C) \<and> (\<forall>H\<in>D. \<exists>x\<in>H. x\<in>C)"
  proof (rule exI, rule conjI[OF centred_trace[OF o f(1)]], rule ballI)
    fix H assume j: "H\<in>D"
    obtain x where x: "x\<in>H" "principal_part(P,r,x)\<in>F" using bspec[OF f(2) j] by blast
    have p: "x\<in>P" by (rule subsetD[OF PowD[OF subsetD[OF t j]] x(1)])
    show "\<exists>x\<in>H. x\<in>trace_of(P,r,F)" by (rule bexI[OF _ x(1)], unfold trace_of_def, rule CollectI[OF p], rule x(2))
  qed
qed

end
