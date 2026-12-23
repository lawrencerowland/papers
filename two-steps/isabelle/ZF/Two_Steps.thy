section \<open>One representative per trace reaches every test in two steps\<close>
theory Two_Steps imports Missing_Offers
begin

text \<open>The test b may be any positive region, even a strict refinement of
  an offer. Both the intermediate offer and the chosen representative
  belong to F. A single positive part common to all three is not required.\<close>

definition two_steps :: "[i,i]\<Rightarrow>o" where
  "two_steps(P,r) \<equiv> \<forall>F\<in>Pow(P). \<exists>C\<in>Pow(F). C \<lesssim> nat \<and>
     (\<forall>b\<in>P. \<forall>a\<in>F. together(P,r,b,a) \<longrightarrow>
        (\<exists>u\<in>F. \<exists>c\<in>C. together(P,r,b,u) \<and> together(P,r,u,c)))"

lemma point_in_meet:
  assumes h: "together(positives(P,r),incl_order(positives(P,r)),b,a)"
  obtains p where "p\<in>b" "p\<in>a"
proof -
  obtain z where z: "z\<in>positives(P,r)" and x: "z\<subseteq>b" and y: "z\<subseteq>a"
    using h unfolding together_def below_part by (blast 9)
  obtain p where "p\<in>z" by (rule not_emptyE[OF pos_live[OF z]])
  thus thesis using that x y by (blast 9)
qed

lemma overlap_from_points:
  assumes o: "request_order(P,r)" and a: "a\<in>positives(P,r)" and b: "b\<in>positives(P,r)"
    and p: "p\<in>a" and q: "q\<in>b" and t: "together(P,r,p,q)"
  shows "together(positives(P,r),incl_order(positives(P,r)),a,b)"
proof -
  obtain v where v: "v\<in>P" and l: "\<langle>v,p\<rangle>\<in>r" and m: "\<langle>v,q\<rangle>\<in>r"
    using t unfolding together_def by (blast 9)
  show ?thesis by (rule common_part[OF a b region_down[OF o pos_region[OF a] v l p]
    region_down[OF o pos_region[OF b] v m q]])
qed

lemma representatives:
  assumes d: "dependent_steps" and i: "E \<lesssim> nat"
    and g: "\<And>p. p\<in>\<Union>F \<Longrightarrow> p\<inter>E\<in>Fin(E)"
  shows "\<exists>C\<in>Pow(F). C \<lesssim> nat \<and> (\<forall>p\<in>\<Union>F. \<exists>c\<in>C. \<exists>q\<in>c. p\<inter>E=q\<inter>E)"
proof -
  define I where "I \<equiv> {s\<in>Fin(E). \<exists>p\<in>\<Union>F. p\<inter>E=s}"
  let ?H = "\<lambda>s c. c\<in>F \<and> (\<exists>q\<in>c. q\<inter>E=s)"
  have t: "I \<lesssim> nat" unfolding I_def by (rule lepoll_trans[OF subset_imp_lepoll[OF Collect_subset] finite_labels[OF i]])
  have x: "\<And>s. s\<in>I \<Longrightarrow> \<exists>c\<in>F. ?H(s,c)" unfolding I_def by (blast 9)
  obtain f where h: "\<forall>s\<in>I. ?H(s,f`s)" by (rule exE[OF pick_from_countable[where R="?H" and Y=F, OF d t x]])
  let ?C = "(\<Union>s\<in>I. {f`s})"
  have c: "?C\<subseteq>F" proof (rule subsetI)
    fix v assume v: "v\<in>?C"
    obtain s where s: "s\<in>I" and b: "v\<in>{f`s}" by (rule UN_E[OF v])
    have a: "v=f`s" by (rule iffD1[OF singleton_iff b])
    show "v\<in>F" using a conjunct1[OF bspec[OF h s]] by simp
  qed
  have k: "?C \<lesssim> nat" by (rule DC_countable_union[where F="\<lambda>s. {f`s}", OF d t], rule countable_cons, rule empty_lepollI)
  show ?thesis
  proof (rule bexI[OF _ PowI[OF c]], rule conjI[OF k], rule ballI)
    fix p assume p: "p\<in>\<Union>F"
    have s: "p\<inter>E\<in>I" unfolding I_def by (rule CollectI[OF g[OF p]], rule bexI[OF _ p], rule refl)
    have y: "f`(p\<inter>E)\<in>?C" by (rule UN_I[OF s], rule singletonI)
    show "\<exists>c\<in>?C. \<exists>q\<in>c. p\<inter>E=q\<inter>E" by (rule bexI[OF _ y], rule bexE[OF conjunct2[OF bspec[OF h s]]], rule bexI, rule sym, assumption+)
  qed
qed

theorem two_step_cover:
  assumes d: "dependent_steps" and h: "trace_graph(X,R)"
  shows "two_steps(positives(cliques(X,R),clique_order(X,R)),incl_order(positives(cliques(X,R),clique_order(X,R))))"
proof (unfold two_steps_def, rule ballI)
  let ?P = "cliques(X,R)"
  let ?r = "clique_order(X,R)"
  let ?B = "positives(?P,?r)"
  let ?m = "\<lambda>a b. together(?B,incl_order(?B),a,b)"
  fix F assume ft: "F\<in>Pow(?B)"
  have f: "F\<subseteq>?B" by (rule PowD[OF ft])
  show "\<exists>C\<in>Pow(F). C \<lesssim> nat \<and>
    (\<forall>b\<in>?B. \<forall>a\<in>F. ?m(b,a) \<longrightarrow> (\<exists>u\<in>F. \<exists>c\<in>C. ?m(b,u) \<and> ?m(u,c)))"
  proof (rule support_for[OF h f])
    fix E assume i: "E \<lesssim> nat" and k: "bridges(?P,?r,\<Union>F,E)"
      and g: "\<And>p. p\<in>\<Union>F \<Longrightarrow> p\<inter>E\<in>Fin(E)"
    obtain C where c: "C\<in>Pow(F)" and t: "C \<lesssim> nat"
      and j: "\<forall>p\<in>\<Union>F. \<exists>c\<in>C. \<exists>q\<in>c. p\<inter>E=q\<inter>E"
      using representatives[OF d i g] by (blast 9)
    show ?thesis
    proof (rule bexI[OF _ c], rule conjI[OF t], intro ballI impI)
      fix b a assume b: "b\<in>?B" and a: "a\<in>F" and m: "?m(b,a)"
      obtain p where l: "p\<in>b" and r: "p\<in>a" by (rule point_in_meet[OF m])
      have p: "p\<in>\<Union>F" using a r by (blast 9)
      obtain v q where v: "v\<in>C" and q: "q\<in>v" and e: "p\<inter>E=q\<inter>E" using bspec[OF j p] by (blast 9)
      have y: "v\<in>F" by (rule subsetD[OF PowD[OF c] v])
      have w: "q\<in>\<Union>F" using y q by (blast 9)
      obtain z u where u: "u\<in>F" and z: "z\<in>u" and g1: "together(?P,?r,z,p)" and g2: "together(?P,?r,z,q)"
        using bridge[OF k p w e] by (blast 9)
      have x1: "?m(b,u)" by (rule overlap_from_points[OF clique_is_order b subsetD[OF f u] l z together_sym[OF g1]])
      have x2: "?m(u,v)" by (rule overlap_from_points[OF clique_is_order subsetD[OF f u] subsetD[OF f y] z q g2])
      show "\<exists>u\<in>F. \<exists>c\<in>C. ?m(b,u) \<and> ?m(u,c)" by (rule bexI[OF _ u], rule bexI[OF _ v], rule conjI[OF x1 x2])
    qed
  qed
qed

end
