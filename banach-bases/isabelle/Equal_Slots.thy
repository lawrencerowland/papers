theory Equal_Slots
 imports Small_Views
begin


section \<open>Separate blocks of slots for successive stages\<close>

text \<open>Stage i has its own copy of an ordinal J. A column g in that
copy is inspected by functions F(i,g,b) with values in Y. Earlier
stages contribute finite sets S(h,k,w) of b's. We store the rank of
each whole restriction, so there is no simultaneous enumeration of
the finite sets.\<close>

definition report_domain :: "[i,i,i]\<Rightarrow>i" where
  "report_domain(M,W,Y) \<equiv> M \<times> W \<times> jump_cardinal(Pow(nat\<times>Y))"

definition wide :: "[i,i,i]\<Rightarrow>i" where
  "wide(M,W,Y) \<equiv> jump_cardinal(Pow(report_domain(M,W,Y)))"

lemma wide_ord: "Ord(wide(M,W,Y))" unfolding wide_def by (rule Ord_jump_cardinal)
lemma wide_size: "\<not>(wide(M,W,Y) \<lesssim> Pow(report_domain(M,W,Y)))"
  unfolding wide_def by (rule no_injection_jump)

definition observation :: "[i,i,[i,i,i]\<Rightarrow>i,i,i]\<Rightarrow>i" where
  "observation(J,U,F,i,g) \<equiv> view_index(J,\<lambda>t. \<lambda>b\<in>U. F(i,t,b),g)"

lemma observation_type:
  fixes F :: "[i,i,i]\<Rightarrow>i"
  assumes j: "Ord(J)" and f: "Finite(U)" and a: "\<And>t b. \<lbrakk>t\<in>J; b\<in>U\<rbrakk> \<Longrightarrow> F(i,t,b)\<in>Y" and g: "g\<in>J"
  shows "observation(J,U,F,i,g)\<in>jump_cardinal(Pow(nat\<times>Y))"
  unfolding observation_def by (rule view_size[OF j _ fn_small[OF f] g], rule lam_type, rule a, assumption+)

lemma observation_eq:
  assumes j: "Ord(J)" and g: "g\<in>J" and k: "k\<in>J" and b: "b\<in>U"
    and e: "observation(J,U,F,i,g)=observation(J,U,F,i,k)"
  shows "F(i,g,b)=F(i,k,b)"
proof -
  have t: "(\<lambda>x\<in>U. F(i,g,x))=(\<lambda>x\<in>U. F(i,k,x))" by (rule view_equal[OF j g k e[unfolded observation_def]])
  have "(\<lambda>x\<in>U. F(i,g,x))`b=(\<lambda>x\<in>U. F(i,k,x))`b" by (simp only: t)
  thus ?thesis by (simp only: beta[OF b])
qed

definition slot_report :: "[i,i,i,[i,i,i]\<Rightarrow>i,[i,i,i]\<Rightarrow>i,i,i,i]\<Rightarrow>i" where
  "slot_report(M,W,Y,S,F,i,P,g) \<equiv>
    {\<langle>h,w,v\<rangle>\<in>report_domain(M,W,Y). h\<in>i \<and> v=observation(wide(M,W,Y),S(h,fst(P`h),w),F,i,g)}"

lemma report_ok: "slot_report(M,W,Y,S,F,i,P,g)\<in>Pow(report_domain(M,W,Y))"
  unfolding slot_report_def by blast

lemma reported:
  assumes h: "h\<in>M" and w: "w\<in>W" and r: "v\<in>jump_cardinal(Pow(nat\<times>Y))" and hi: "h\<in>i"
  shows "\<langle>h,w,v\<rangle>\<in>slot_report(M,W,Y,S,F,i,P,g) \<longleftrightarrow> v=observation(wide(M,W,Y),S(h,fst(P`h),w),F,i,g)"
proof -
  have t: "\<langle>h,w,v\<rangle>\<in>report_domain(M,W,Y)" unfolding report_domain_def by (rule SigmaI[OF h SigmaI[OF w r]])
  show ?thesis unfolding slot_report_def by (simp add: t hi)
qed

lemma reports_equal:
  fixes S F :: "[i,i,i]\<Rightarrow>i"
  assumes h: "h\<in>M" and w: "w\<in>W" and hi: "h\<in>i" and g: "g\<in>wide(M,W,Y)" and k: "k\<in>wide(M,W,Y)"
    and f: "Finite(S(h,fst(P`h),w))" and b: "b\<in>S(h,fst(P`h),w)"
    and a: "\<And>t b. \<lbrakk>t\<in>wide(M,W,Y); b\<in>S(h,fst(P`h),w)\<rbrakk> \<Longrightarrow> F(i,t,b)\<in>Y"
    and e: "slot_report(M,W,Y,S,F,i,P,g)=slot_report(M,W,Y,S,F,i,P,k)"
  shows "F(i,g,b)=F(i,k,b)"
proof -
  let ?J="wide(M,W,Y)"
  let ?v="observation(?J,S(h,fst(P`h),w),F,i,g)"
  have t: "?v\<in>jump_cardinal(Pow(nat\<times>Y))" by (rule observation_type[where F=F and i=i, OF wide_ord f a g])
  have r: "\<langle>h,w,?v\<rangle>\<in>slot_report(M,W,Y,S,F,i,P,k)" by (subst e[symmetric], rule iffD2[OF reported[OF h w t hi]], rule refl)
  show ?thesis by (rule observation_eq[OF wide_ord g k b iffD1[OF reported[where S=S and F=F and P=P, OF h w t hi] r]])
qed

definition next_slots :: "[i,i,i,[i,i,i]\<Rightarrow>i,[i,i,i]\<Rightarrow>i,i]\<Rightarrow>i" where
  "next_slots(M,W,Y,S,F,i) \<equiv> transrec(i,\<lambda>i P. get_pair(wide(M,W,Y),\<lambda>g. slot_report(M,W,Y,S,F,i,P,g)))"

lemma slots_eq:
  "next_slots(M,W,Y,S,F,i)=get_pair(wide(M,W,Y),
      \<lambda>g. slot_report(M,W,Y,S,F,i,\<lambda>h\<in>i. next_slots(M,W,Y,S,F,h),g))"
  by (rule def_transrec[OF next_slots_def])

lemma slots_rules:
  fixes M W Y i :: i and S F :: "[i,i,i]\<Rightarrow>i"
  defines "J\<equiv>wide(M,W,Y)" and "q\<equiv>next_slots(M,W,Y,S,F,i)"
    and "G\<equiv>\<lambda>g. slot_report(M,W,Y,S,F,i,\<lambda>h\<in>i. next_slots(M,W,Y,S,F,h),g)"
  shows "q\<in>J\<times>J" "fst(q)\<noteq>snd(q)" "G(fst(q))=G(snd(q))"
proof -
  have o: "Ord(J)" unfolding J_def by (rule wide_ord)
  have size: "\<not>(J \<lesssim> Pow(report_domain(M,W,Y)))" unfolding J_def by (rule wide_size)
  have t: "\<And>g. g\<in>J \<Longrightarrow> G(g)\<in>Pow(report_domain(M,W,Y))" unfolding G_def by (rule report_ok)
  have e: "q=get_pair(J,G)" unfolding q_def J_def G_def by (rule slots_eq)
  note a=get_pair_law[where F=G, OF o size t]
  show "q\<in>J\<times>J" by (simp only: e conjunct1[OF a])
  show "fst(q)\<noteq>snd(q)" by (subst e, subst e, rule conjunct1[OF conjunct2[OF a]])
  show "G(fst(q))=G(snd(q))" by (simp only: e conjunct2[OF conjunct2[OF a]])
qed

definition aligned :: "[i,i,i,[i,i,i]\<Rightarrow>i,[i,i,i]\<Rightarrow>i,i]\<Rightarrow>o" where
  "aligned(M,W,J,S,F,P) \<equiv> P\<in>M -> J\<times>J \<and>
    (\<forall>i\<in>M. fst(P`i)\<noteq>snd(P`i) \<and>
       (\<forall>h\<in>i. \<forall>w\<in>W. \<forall>b\<in>S(h,fst(P`h),w). F(i,fst(P`i),b)=F(i,snd(P`i),b)))"

theorem align_slots:
  fixes S F :: "[i,i,i]\<Rightarrow>i"
  assumes m: "Ord(M)" and s: "\<And>i g w. \<lbrakk>i\<in>M; g\<in>wide(M,W,Y); w\<in>W\<rbrakk> \<Longrightarrow> S(i,g,w)\<in>Fin(B)"
    and f: "\<And>i g b. \<lbrakk>i\<in>M; g\<in>wide(M,W,Y); b\<in>B\<rbrakk> \<Longrightarrow> F(i,g,b)\<in>Y"
  shows "\<exists>P. aligned(M,W,wide(M,W,Y),S,F,P)"
proof -
  let ?J="wide(M,W,Y)"
  let ?q="\<lambda>i. next_slots(M,W,Y,S,F,i)"
  let ?p="\<lambda>i\<in>M. ?q(i)"
  have p: "?p\<in>M -> ?J\<times>?J" by (rule lam_type, rule slots_rules(1))
  show ?thesis
  proof (rule exI[where x="?p"], unfold aligned_def, rule conjI[OF p], rule ballI)
    fix i assume i: "i\<in>M"
    have qi: "?p`i=?q(i)" by (rule beta[OF i])
    have a: "fst(?p`i)\<noteq>snd(?p`i)" by (simp only: qi, rule slots_rules(2))
    show "fst(?p`i)\<noteq>snd(?p`i) \<and>
       (\<forall>h\<in>i. \<forall>w\<in>W. \<forall>b\<in>S(h,fst(?p`h),w). F(i,fst(?p`i),b)=F(i,snd(?p`i),b))"
    proof (rule conjI[OF a], intro ballI)
      fix h w b assume hi: "h\<in>i" and w: "w\<in>W" and b: "b\<in>S(h,fst(?p`h),w)"
      note h=subsetD[OF OrdmemD[OF i m] hi]
      let ?r="\<lambda>h\<in>i. ?q(h)"
      have e: "?r`h=?p`h" by (simp only: beta[OF hi] beta[OF h])
      have u: "S(h,fst(?r`h),w)\<in>Fin(B)" by (subst e, rule s[OF h fst_type[OF apply_type[OF p h]] w])
      have br: "b\<in>S(h,fst(?r`h),w)" by (simp only: e b)
      have q: "?q(i)\<in>?J\<times>?J" by (rule slots_rules(1))
      show "F(i,fst(?p`i),b)=F(i,snd(?p`i),b)"
        by (simp only: qi,
            rule reports_equal[where S=S and F=F and P="?r", OF h w hi fst_type[OF q] snd_type[OF q] Fin_into_Finite[OF u] br],
            rule f[OF i], assumption, rule subsetD[OF FinD[OF u]], assumption, rule slots_rules(3))
    qed
  qed
qed

lemma al_map: "aligned(M,W,J,S,F,P) \<Longrightarrow> P\<in>M -> J\<times>J" unfolding aligned_def by blast

lemma al_distinct: "\<lbrakk>aligned(M,W,J,S,F,P); i\<in>M\<rbrakk> \<Longrightarrow> fst(P`i)\<noteq>snd(P`i)"
  unfolding aligned_def by blast

lemma al_agree:
  assumes p: "aligned(M,W,J,S,F,P)" and i: "i\<in>M" and hi: "h\<in>i"
    and w: "w\<in>W" and b: "b\<in>S(h,fst(P`h),w)"
  shows "F(i,fst(P`i),b)=F(i,snd(P`i),b)"
  by (rule bspec[OF bspec[OF bspec[OF conjunct2[OF bspec[OF conjunct2[OF p[unfolded aligned_def]] i]] hi] w] b])

end
