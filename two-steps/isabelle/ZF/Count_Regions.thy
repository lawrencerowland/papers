section \<open>The trace of a condition distinguishes incompatible regions\<close>
theory Count_Regions imports Trace_Bridge
begin

lemma points_together:
  assumes a: "request_order(P,r)" and f: "F\<subseteq>positives(P,r)"
    and d: "\<forall>A\<in>F. \<forall>B\<in>F. together(positives(P,r),incl_order(positives(P,r)),A,B) \<longrightarrow> A=B"
    and j: "A\<in>F" and k: "B\<in>F" and p: "p\<in>A" and q: "q\<in>B" and t: "together(P,r,p,q)"
  shows "A=B"
proof -
  have h: "A\<in>positives(P,r)" and i: "B\<in>positives(P,r)" by (rule subsetD[OF f j], rule subsetD[OF f k])
  obtain v where v: "v\<in>P" and l: "\<langle>v,p\<rangle>\<in>r" and m: "\<langle>v,q\<rangle>\<in>r" using t unfolding together_def by blast
  have x: "v\<in>A" by (rule region_down[OF a pos_region[OF h] v l p])
  have y: "v\<in>B" by (rule region_down[OF a pos_region[OF i] v m q])
  show ?thesis by (rule mp[OF bspec[OF bspec[OF d j] k] common_part[OF h i x y]])
qed

lemma count_by_trace:
  assumes a: "request_order(P,r)" and f: "F\<subseteq>positives(P,r)"
    and d: "\<forall>A\<in>F. \<forall>B\<in>F. together(positives(P,r),incl_order(positives(P,r)),A,B) \<longrightarrow> A=B"
    and i: "E \<lesssim> nat" and g: "\<And>p. p\<in>\<Union>F \<Longrightarrow> p\<inter>E\<in>Fin(E)"
    and b: "\<And>p q. \<lbrakk>p\<in>\<Union>F; q\<in>\<Union>F; p\<inter>E=q\<inter>E\<rbrakk> \<Longrightarrow> \<exists>v\<in>\<Union>F. together(P,r,v,p) \<and> together(P,r,v,q)"
  shows "F \<lesssim> nat"
proof -
  obtain k where k: "k\<in>inj(Fin(E),nat)" using finite_labels[OF i] unfolding lepoll_def by blast
  let ?Z = "\<lambda>A n. \<exists>p\<in>A. k`(p\<inter>E)=n"
  show ?thesis
  proof (rule numbered_by[where C="?Z"])
    fix A assume j: "A\<in>F"
    obtain p where p: "p\<in>A" by (rule not_emptyE[OF pos_live[OF subsetD[OF f j]]])
    have l: "p\<inter>E\<in>Fin(E)" by (rule g, use p j in blast)
    show "\<exists>n\<in>nat. ?Z(A,n)" by (rule bexI[OF _ apply_type[OF inj_is_fun[OF k] l]], use p in blast)
  next
    fix A B n assume j: "A\<in>F" and h: "B\<in>F" and "n\<in>nat" and u: "?Z(A,n)" and w: "?Z(B,n)"
    obtain p where p: "p\<in>A" and s: "k`(p\<inter>E)=n" using u by blast
    obtain q where q: "q\<in>B" and t: "k`(q\<inter>E)=n" using w by blast
    have l: "p\<in>\<Union>F" and m: "q\<in>\<Union>F" using j h p q by blast+
    have e: "p\<inter>E=q\<inter>E" by (rule inj_apply_equality[OF k trans[OF s sym[OF t]] g[OF l] g[OF m]])
    obtain v C where c: "C\<in>F" and v: "v\<in>C" and y: "together(P,r,v,p)" and z: "together(P,r,v,q)"
      using b[OF l m e] by blast
    show "A=B" by (rule trans[OF sym[OF points_together[OF a f d c j v p y]] points_together[OF a f d c h v q z]])
  qed
qed

theorem completed_ccc:
  assumes h: "trace_graph(X,R)"
  shows "req_ccc(positives(cliques(X,R),clique_order(X,R)),incl_order(positives(cliques(X,R),clique_order(X,R))))"
proof (unfold req_ccc_def, intro ballI impI)
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  let ?C = "positives(?P,?r)"
  fix F assume f: "F\<in>Pow(?C)" and d: "\<forall>A\<in>F. \<forall>B\<in>F. together(?C,incl_order(?C),A,B) \<longrightarrow> A=B"
  show "F \<lesssim> nat"
  proof (rule support_for[OF h PowD[OF f]])
    fix E assume i: "E \<lesssim> nat" and b: "bridges(?P,?r,\<Union>F,E)"
    and g: "\<And>p. p\<in>\<Union>F \<Longrightarrow> p\<inter>E\<in>Fin(E)"
    show "F \<lesssim> nat" by (rule count_by_trace[OF clique_is_order PowD[OF f] d i], erule g,
      rule bridge[OF b], assumption+)
  qed
qed

end
