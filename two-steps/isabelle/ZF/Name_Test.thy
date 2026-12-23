section \<open>A disjoint table exists exactly when countably many offers suffice\<close>
theory Name_Test imports No_Injection
begin

text \<open>W(i) is the region where answer i is allowed. It may be the
  offer itself or the join of all offers that meet it. The table may
  omit labels or give them value zero. In the paper a forcing name
  supplies such a table, and the table gives a name using ground
  values. Here we check the exact algebraic equivalence in ZF.\<close>

definition has_table :: "[i,i,i,i,i\<Rightarrow>i]\<Rightarrow>o" where
  "has_table(P,r,b,F,W) \<equiv> \<exists>I\<in>Pow(F). \<exists>f\<in>I->regions(P,r).
      single_row(P,r,I,\<lambda>i. f`i) \<and> b\<subseteq>saturated(P,r,\<Union>i\<in>I. f`i) \<and>
      (\<forall>i\<in>I. f`i\<subseteq>b\<inter>W(i))"

definition earlier :: "[i,i,i,i\<Rightarrow>i]\<Rightarrow>i" where
  "earlier(C,k,i,W) \<equiv> (\<Union>j\<in>{j\<in>C. k`j<k`i}. W(j))"

definition part_at :: "[i,i,i,i,i,i,i\<Rightarrow>i]\<Rightarrow>i" where
  "part_at(P,r,b,C,k,i,W) \<equiv> (b\<inter>W(i))\<inter>perpendicular(P,r,earlier(C,k,i,W))"

lemma part_region:
  assumes b: "b\<in>regions(P,r)" and w: "\<And>i. i\<in>C \<Longrightarrow> W(i)\<in>regions(P,r)" and i: "i\<in>C"
  shows "part_at(P,r,b,C,k,i,W)\<in>regions(P,r)"
proof -
  have e: "earlier(C,k,i,W)\<subseteq>P" unfolding earlier_def using w by (blast dest: region_sub)
  show ?thesis unfolding part_at_def by (rule meet_region[OF meet_region[OF b w[OF i]] perp_region[OF e]])
qed

lemma first_only:
  assumes a: "request_order(P,r)" and j: "j\<in>C" and l: "k`j<k`i"
    and x: "p\<in>part_at(P,r,b,C,k,i,W)" and y: "p\<in>part_at(P,r,b,C,k,j,W)"
  shows False
proof -
  have h: "p\<in>earlier(C,k,i,W)" unfolding earlier_def
    by (rule UN_I[OF CollectI[where P="\<lambda>z. k`z<k`i", OF j l]], rule IntD2[OF IntD1[OF y[unfolded part_at_def]]])
  have d: "p\<in>perpendicular(P,r,earlier(C,k,i,W))" by (rule IntD2[OF x[unfolded part_at_def]])
  have "p\<in>earlier(C,k,i,W)\<inter>perpendicular(P,r,earlier(C,k,i,W))" by (rule IntI[OF h d])
  thus False by (simp add: perp_disjoint[OF a])
qed

lemma parts_disjoint:
  assumes a: "request_order(P,r)" and k: "k\<in>inj(C,nat)" and i: "i\<in>C" and j: "j\<in>C" and n: "i\<noteq>j"
  shows "part_at(P,r,b,C,k,i,W)\<inter>part_at(P,r,b,C,k,j,W)=0"
proof (rule equals0I)
  fix p assume p: "p\<in>part_at(P,r,b,C,k,i,W)\<inter>part_at(P,r,b,C,k,j,W)"
  have u: "Ord(k`i)" and v: "Ord(k`j)" by (rule nat_into_Ord[OF apply_type[OF inj_is_fun[OF k] i]],
    rule nat_into_Ord[OF apply_type[OF inj_is_fun[OF k] j]])
  show False
  proof (rule Ord_linear_lt[OF u v])
    assume l: "k`i<k`j" show False by (rule first_only[OF a i l IntD2[OF p] IntD1[OF p]])
  next
    assume l: "k`i=k`j" show False by (rule n[THEN notE, OF inj_apply_equality[OF k l i j]])
  next
    assume l: "k`j<k`i" show False by (rule first_only[OF a j l IntD1[OF p] IntD2[OF p]])
  qed
qed

lemma first_compatible:
  assumes k: "k\<in>inj(C,nat)" and h: "\<exists>i\<in>C. T(i)"
  obtains i where "i\<in>C" "T(i)" "\<forall>j\<in>C. k`j<k`i \<longrightarrow> \<not>T(j)"
proof -
  let ?H = "\<lambda>n. \<exists>i\<in>C. k`i=n \<and> T(i)"
  let ?m = "\<mu> n. ?H(n)"
  obtain j where j: "j\<in>C" and tj: "T(j)" using h by blast
  have ord: "\<And>i. i\<in>C \<Longrightarrow> Ord(k`i)" by (rule nat_into_Ord, erule apply_type[OF inj_is_fun[OF k]])
  have p: "?H(k`j)" by (rule bexI[OF _ j], rule conjI[OF refl tj])
  have l: "?H(?m)" by (rule LeastI[where P="?H" and i="k`j", OF p ord[OF j]])
  obtain i where i: "i\<in>C" and s: "k`i=?m" and t: "T(i)" using l by blast
  have z: "\<forall>u\<in>C. k`u<k`i \<longrightarrow> \<not>T(u)"
  proof (intro ballI impI notI)
    fix u assume u: "u\<in>C" and lt: "k`u<k`i" and tu: "T(u)"
    have q: "?H(k`u)" by (rule bexI[OF _ u], rule conjI[OF refl tu])
    have le: "?m \<le> k`u" by (rule Least_le[where P="?H" and i="k`u", OF q ord[OF u]])
    have "k`i \<le> k`u" by (subst s, rule le)
    thus False by (rule lt_irrefl[OF lt_trans2[OF lt]])
  qed
  show thesis by (rule that[OF i t z])
qed

lemma part_hits:
  assumes a: "request_order(P,r)" and b: "b\<in>regions(P,r)"
    and w: "\<And>i. i\<in>C \<Longrightarrow> W(i)\<in>regions(P,r)" and k: "k\<in>inj(C,nat)"
    and d: "b\<subseteq>saturated(P,r,\<Union>i\<in>C. W(i))" and z: "z\<in>b"
  shows "\<exists>i\<in>C. \<exists>v\<in>part_at(P,r,b,C,k,i,W). \<langle>v,z\<rangle>\<in>r"
proof -
  let ?T = "\<lambda>i. \<exists>v\<in>W(i). \<langle>v,z\<rangle>\<in>r"
  have zp: "z\<in>P" by (rule subsetD[OF region_sub[OF b] z])
  have e: "{W(i). i\<in>C}\<subseteq>regions(P,r)" using w by blast
  have t: "\<exists>i\<in>C. ?T(i)" using regular_density[OF a e subsetD[OF d z] zp req_refl[OF a zp]] by blast
  show ?thesis
  proof (rule first_compatible[where T="?T", OF k t])
    fix i assume i: "i\<in>C" and t: "?T(i)" and l: "\<forall>j\<in>C. k`j<k`i \<longrightarrow> \<not>?T(j)"
    obtain v where v: "v\<in>W(i)" and h: "\<langle>v,z\<rangle>\<in>r" using t by blast
    have vp: "v\<in>P" by (rule subsetD[OF region_sub[OF w[OF i]] v])
    have vb: "v\<in>b" by (rule region_down[OF a b vp h z])
    have r: "v\<in>perpendicular(P,r,earlier(C,k,i,W))"
    proof (unfold perpendicular_def, rule CollectI[OF vp], intro ballI notI)
      fix y assume y: "y\<in>earlier(C,k,i,W)" and u: "together(P,r,v,y)"
      obtain j where j: "j\<in>C" and o: "k`j<k`i" and g: "y\<in>W(j)" using y unfolding earlier_def by blast
      obtain x where x: "x\<in>P" and p: "\<langle>x,v\<rangle>\<in>r" and q: "\<langle>x,y\<rangle>\<in>r"
        using u unfolding together_def by blast
      have "?T(j)" by (rule bexI[OF _ region_down[OF a w[OF j] x q g]], rule req_trans[OF a x vp zp p h])
      thus False using mp[OF bspec[OF l j] o] by blast
    qed
    have j: "v\<in>part_at(P,r,b,C,k,i,W)" unfolding part_at_def by (rule IntI[OF IntI[OF vb v] r])
    show ?thesis by (rule bexI[OF _ i], rule bexI[OF _ j], rule h)
  qed
qed

lemma parts_cover:
  assumes a: "request_order(P,r)" and b: "b\<in>regions(P,r)"
    and w: "\<And>i. i\<in>C \<Longrightarrow> W(i)\<in>regions(P,r)" and k: "k\<in>inj(C,nat)"
    and d: "b\<subseteq>saturated(P,r,\<Union>i\<in>C. W(i))"
  shows "b\<subseteq>saturated(P,r,\<Union>i\<in>C. part_at(P,r,b,C,k,i,W))"
proof -
  let ?A = "(\<Union>i\<in>C. part_at(P,r,b,C,k,i,W))"
  show ?thesis
  proof (rule subsetI)
    fix p assume p: "p\<in>b"
    have u: "p\<in>P" by (rule subsetD[OF region_sub[OF b] p])
    show "p\<in>saturated(P,r,?A)"
    proof (unfold saturated_def, subst perpendicular_def, rule CollectI[OF u], intro ballI notI)
      fix t assume t: "t\<in>perpendicular(P,r,?A)" and h: "together(P,r,p,t)"
      obtain z where z: "z\<in>P" and f: "\<langle>z,p\<rangle>\<in>r" and g: "\<langle>z,t\<rangle>\<in>r"
        using h unfolding together_def by blast
      have x: "z\<in>b" by (rule region_down[OF a b z f p])
      have y: "z\<in>perpendicular(P,r,?A)" by (rule perp_down[OF a z g t])
      obtain i v where i: "i\<in>C" and v: "v\<in>part_at(P,r,b,C,k,i,W)" and e: "\<langle>v,z\<rangle>\<in>r"
        using part_hits[OF a b w k d x] by blast
      have vp: "v\<in>P" by (rule subsetD[OF region_sub[OF part_region[OF b w i]] v])
      have "v\<in>?A\<inter>perpendicular(P,r,?A)" by (rule IntI[OF _ perp_down[OF a vp e y]], rule UN_I[OF i], rule v)
      thus False by (simp add: perp_disjoint[OF a])
    qed
  qed
qed

theorem name_test:
  assumes a: "request_order(P,r)" and ccc: "req_ccc(positives(P,r),incl_order(positives(P,r)))"
    and b: "b\<in>regions(P,r)" and w: "\<And>i. i\<in>F \<Longrightarrow> W(i)\<in>regions(P,r)"
  shows "has_table(P,r,b,F,W) \<longleftrightarrow>
    (\<exists>C\<in>Pow(F). C \<lesssim> nat \<and> b\<subseteq>saturated(P,r,\<Union>i\<in>C. W(i)))"
proof
  assume h: "has_table(P,r,b,F,W)"
  obtain I f where i: "I\<in>Pow(F)" and u: "single_row(P,r,I,\<lambda>i. f`i)"
    and d: "b\<subseteq>saturated(P,r,\<Union>i\<in>I. f`i)" and s: "\<forall>i\<in>I. f`i\<subseteq>b\<inter>W(i)"
    using h unfolding has_table_def by blast
  let ?C = "possible(I,\<lambda>i. f`i)"
  have k: "?C \<lesssim> nat" by (rule count_possible[OF ccc u])
  have t: "?C\<in>Pow(F)" using i unfolding possible_def by blast
  have z: "(\<Union>i\<in>I. f`i)\<subseteq>(\<Union>i\<in>?C. W(i))"
  proof (rule subsetI)
    fix v assume v: "v\<in>(\<Union>i\<in>I. f`i)"
    obtain j where j: "j\<in>I" and y: "v\<in>f`j" by (rule UN_E[OF v])
    have q: "j\<in>?C" using j y unfolding possible_def by blast
    show "v\<in>(\<Union>i\<in>?C. W(i))" by (rule UN_I[OF q], rule IntD2[OF subsetD[OF bspec[OF s j] y]])
  qed
  show "\<exists>C\<in>Pow(F). C \<lesssim> nat \<and> b\<subseteq>saturated(P,r,\<Union>i\<in>C. W(i))"
    by (rule bexI[OF _ t], rule conjI[OF k subset_trans[OF d sat_mono[OF z]]])
next
  assume h: "\<exists>C\<in>Pow(F). C \<lesssim> nat \<and> b\<subseteq>saturated(P,r,\<Union>i\<in>C. W(i))"
  obtain C where c: "C\<in>Pow(F)" and t: "C \<lesssim> nat" and d: "b\<subseteq>saturated(P,r,\<Union>i\<in>C. W(i))" using h by blast
  obtain k where k: "k\<in>inj(C,nat)" using t unfolding lepoll_def by blast
  let ?Z = "\<lambda>i. part_at(P,r,b,C,k,i,W)"
  let ?f = "\<lambda>i\<in>C. ?Z(i)"
  have y: "\<And>i. i\<in>C \<Longrightarrow> W(i)\<in>regions(P,r)" by (rule w, erule subsetD[OF PowD[OF c]])
  have f: "?f\<in>C->regions(P,r)" proof (rule lam_type)
    fix i assume i: "i\<in>C"
    show "?Z(i)\<in>regions(P,r)" by (rule part_region[where W=W and k=k, OF b _ i], erule y)
  qed
  have row: "single_row(P,r,C,\<lambda>i. ?f`i)"
  proof (unfold single_row_def, rule conjI)
    show "\<forall>i\<in>C. ?f`i\<in>regions(P,r)" by (intro ballI, erule apply_type[OF f])
    show "\<forall>i\<in>C. \<forall>j\<in>C. i\<noteq>j \<longrightarrow> ?f`i\<inter>?f`j=0"
    proof (intro ballI impI)
      fix i j assume i: "i\<in>C" and j: "j\<in>C" and n: "i\<noteq>j"
      show "?f`i\<inter>?f`j=0" by (simp only: beta[OF i] beta[OF j] parts_disjoint[OF a k i j n])
    qed
  qed
  have eq: "(\<Union>i\<in>C. ?f`i)=(\<Union>i\<in>C. ?Z(i))" by (rule UN_cong[OF refl], erule beta)
  have cover: "b\<subseteq>saturated(P,r,\<Union>i\<in>C. ?f`i)" by (subst eq, rule parts_cover[where W=W, OF a b _ k d], erule y)
  have sub: "\<forall>i\<in>C. ?f`i\<subseteq>b\<inter>W(i)" by (rule ballI, subst beta, assumption, unfold part_at_def, rule Int_lower1)
  show "has_table(P,r,b,F,W)" unfolding has_table_def
    by (rule bexI[OF _ c], rule bexI[OF _ f], rule conjI[OF row conjI[OF cover sub]])
qed

end
