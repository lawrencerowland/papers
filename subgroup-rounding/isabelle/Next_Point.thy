theory Next_Point
 imports Finite_Ranks
begin

section \<open>Enumerate a set if there is a common rule for the next point\<close>

lemma partial_enumeration:
  fixes h :: "i\<Rightarrow>i"
  assumes o: "Ord(i)" and a: "\<And>k. k\<in>i \<Longrightarrow> h(k)\<in>Y \<and> (\<forall>t\<in>k. h(t)\<noteq>h(k))"
  shows "(\<lambda>k\<in>i. h(k))\<in>inj(i,Y)"
proof (unfold inj_def, rule CollectI, rule lam_type, rule conjunct1[OF a], assumption, intro ballI impI)
  fix k t assume k: "k\<in>i" and t: "t\<in>i" and e: "(\<lambda>s\<in>i. h(s))`k=(\<lambda>s\<in>i. h(s))`t"
  have z: "h(k)=h(t)" using e by (simp only: beta[OF k] beta[OF t])
  have b: "k\<notin>t" by (rule notI, drule bspec[OF conjunct2[OF a[OF t]]], erule notE, rule z)
  have c: "t\<notin>k" by (rule notI, drule bspec[OF conjunct2[OF a[OF k]]], erule notE, rule sym[OF z])
  show "k=t" using Ord_linear[OF Ord_in_Ord[OF o k] Ord_in_Ord[OF o t]] b c by (blast 4)
qed

lemma enumeration_unfinished:
  assumes bad: "\<not>wo_set(Y)" and o: "Ord(i)" and f: "f\<in>inj(i,Y)"
  shows "Y-range(f)\<noteq>0"
proof
  assume d: "Y-range(f)=0"
  have e: "range(f)=Y" using d fun_is_rel[OF inj_is_fun[OF f]] by blast
  have b: "converse(f)\<in>bij(Y,i)" using bij_converse_bij[OF inj_bij_range[OF f]] by (simp only: e)
  have a: "Y \<lesssim> i" unfolding lepoll_def by (rule exI, rule bij_is_inj[OF b])
  show False by (rule notE[OF bad wo_small[OF a wo_ord[OF o]]])
qed

lemma wellorder_by_next:
  fixes H :: "[i,i]\<Rightarrow>i"
  assumes fresh: "\<And>i s. \<lbrakk>i\<in>jump_cardinal(Y); s\<in>inj(i,Y); Y-range(s)\<noteq>0\<rbrakk> \<Longrightarrow> H(i,s)\<in>Y-range(s)"
  shows "wo_set(Y)"
proof (rule ccontr)
  assume bad: "\<not>wo_set(Y)"
  let ?K = "jump_cardinal(Y)"
  let ?h = "\<lambda>i. transrec(i,H)"
  have o: "Ord(?K)" by (rule Ord_jump_cardinal)
  have a: "\<And>i. i\<in>?K \<Longrightarrow> ?h(i)\<in>Y \<and> (\<forall>t\<in>i. ?h(t)\<noteq>?h(i))"
  proof -
    fix i assume i: "i\<in>?K"
    show "?h(i)\<in>Y \<and> (\<forall>t\<in>i. ?h(t)\<noteq>?h(i))" using Ord_in_Ord[OF o i] i
    proof (induct i rule: trans_induct)
      case (step i)
      note ord=step.hyps(1) and ih=step.hyps(2) and k=step.prems
      let ?s="\<lambda>t\<in>i. ?h(t)"
      have e: "?s\<in>inj(i,Y)" by (rule partial_enumeration[OF ord], rule ih, assumption, rule subsetD[OF OrdmemD[OF k o]], assumption)
      have p: "?h(i)\<in>Y-range(?s)" by (subst transrec, rule fresh[OF k e enumeration_unfinished[OF bad ord e]])
      show "?h(i)\<in>Y \<and> (\<forall>t\<in>i. ?h(t)\<noteq>?h(i))"
      proof (rule conjI[OF DiffD1[OF p]], rule ballI)
        fix t assume t: "t\<in>i"
        have u: "?h(t)\<in>range(?s)" using apply_rangeI[OF inj_is_fun[OF e] t] by (simp only: beta[OF t])
        show "?h(t)\<noteq>?h(i)" by (rule notI, rule notE[OF DiffD2[OF p]], erule subst, rule u)
      qed
    qed
  qed
  have "?K \<lesssim> Y" unfolding lepoll_def by (rule exI, rule partial_enumeration[OF o a])
  then show False by (rule notE[OF no_injection_jump])
qed

end
