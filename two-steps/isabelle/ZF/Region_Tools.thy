section \<open>Complete Boolean algebras of regions\<close>
theory Region_Tools imports Dense_Requests
begin

subsection \<open>Orthogonality of two conditions\<close>

text \<open>Every condition is compatible with itself. Two conditions
  are orthogonal when they have no common strengthening. The fixed
  points of double orthogonal will form a complete Boolean algebra.\<close>

definition perpendicular :: "[i,i,i]\<Rightarrow>i" where
  "perpendicular(P,r,A) \<equiv> {p\<in>P. \<forall>q\<in>A. \<not>together(P,r,p,q)}"

definition saturated :: "[i,i,i]\<Rightarrow>i" where
  "saturated(P,r,A) \<equiv> perpendicular(P,r,perpendicular(P,r,A))"

definition regions :: "[i,i]\<Rightarrow>i" where
  "regions(P,r) \<equiv> {A\<in>Pow(P). saturated(P,r,A)=A}"

lemma req_refl: "\<lbrakk>request_order(P,r); p\<in>P\<rbrakk> \<Longrightarrow> \<langle>p,p\<rangle>\<in>r"
  unfolding request_order_def by blast
lemma req_trans: "\<lbrakk>request_order(P,r); p\<in>P; q\<in>P; t\<in>P; \<langle>p,q\<rangle>\<in>r; \<langle>q,t\<rangle>\<in>r\<rbrakk> \<Longrightarrow> \<langle>p,t\<rangle>\<in>r"
  unfolding request_order_def by blast
lemma together_sym: "together(P,r,p,q) \<Longrightarrow> together(P,r,q,p)" unfolding together_def by blast
lemma below_together:
  assumes a: "request_order(P,r)" and p: "p\<in>P" and b: "\<langle>p,q\<rangle>\<in>r"
  shows "together(P,r,p,q)"
  unfolding together_def by (rule bexI[OF _ p], rule conjI[OF req_refl[OF a p] b])
lemma together_refl: "\<lbrakk>request_order(P,r); p\<in>P\<rbrakk> \<Longrightarrow> together(P,r,p,p)"
  by (rule below_together, assumption+, erule req_refl, assumption)

lemma perp_sub: "perpendicular(P,r,A)\<subseteq>P" unfolding perpendicular_def by blast
lemma perp_anti: "A\<subseteq>B \<Longrightarrow> perpendicular(P,r,B)\<subseteq>perpendicular(P,r,A)"
  unfolding perpendicular_def by blast
lemma sat_mono: "A\<subseteq>B \<Longrightarrow> saturated(P,r,A)\<subseteq>saturated(P,r,B)"
  unfolding saturated_def by (rule perp_anti, erule perp_anti)
lemma sat_sub: "saturated(P,r,A)\<subseteq>P" unfolding saturated_def by (rule perp_sub)

lemma sat_inc:
  assumes s: "A\<subseteq>P"
  shows "A\<subseteq>saturated(P,r,A)"
  using s unfolding saturated_def perpendicular_def by (blast dest: together_sym)

lemma perp_fixed: "saturated(P,r,perpendicular(P,r,A))=perpendicular(P,r,A)" if "A\<subseteq>P"
  proof (rule equalityI)
  show "saturated(P,r,perpendicular(P,r,A))\<subseteq>perpendicular(P,r,A)"
    by (subst saturated_def, rule perp_anti, rule sat_inc[OF that, unfolded saturated_def])
  show "perpendicular(P,r,A)\<subseteq>saturated(P,r,perpendicular(P,r,A))" by (rule sat_inc[OF perp_sub])
qed

lemma sat_region: "saturated(P,r,A)\<in>regions(P,r)"
  by (unfold regions_def, rule CollectI[OF PowI[OF sat_sub]], unfold saturated_def, rule perp_fixed[OF perp_sub, unfolded saturated_def])

lemma region_sub: "A\<in>regions(P,r) \<Longrightarrow> A\<subseteq>P" unfolding regions_def by blast
lemma region_fixed: "A\<in>regions(P,r) \<Longrightarrow> saturated(P,r,A)=A" unfolding regions_def by blast
lemma perp_region: "A\<subseteq>P \<Longrightarrow> perpendicular(P,r,A)\<in>regions(P,r)"
  by (unfold regions_def, rule CollectI[OF PowI[OF perp_sub]], erule perp_fixed)
lemma least_region:
  assumes a: "A\<in>regions(P,r)" and s: "B\<subseteq>A"
  shows "saturated(P,r,B)\<subseteq>A"
  using sat_mono[OF s, where P=P and r=r] by (simp only: region_fixed[OF a])

lemma perp_down:
  assumes a: "request_order(P,r)" and p: "p\<in>P" and m: "\<langle>p,q\<rangle>\<in>r" and q: "q\<in>perpendicular(P,r,A)"
  shows "p\<in>perpendicular(P,r,A)"
proof (unfold perpendicular_def, rule CollectI[OF p], intro ballI notI)
  fix u assume u: "u\<in>A" and t: "together(P,r,p,u)"
  obtain z where z: "z\<in>P" and h: "\<langle>z,p\<rangle>\<in>r" and k: "\<langle>z,u\<rangle>\<in>r" using t unfolding together_def by blast
  have d: "\<langle>z,q\<rangle>\<in>r" by (rule req_trans[OF a z p subsetD[OF perp_sub q] h m])
  have "together(P,r,q,u)" unfolding together_def by (rule bexI[OF _ z], rule conjI[OF d k])
  thus False using u q unfolding perpendicular_def by blast
qed

lemma region_down:
  assumes a: "request_order(P,r)" and s: "A\<in>regions(P,r)" and p: "p\<in>P"
     and m: "\<langle>p,q\<rangle>\<in>r" and q: "q\<in>A"
  shows "p\<in>A"
proof -
  have e: "q\<in>saturated(P,r,A)" by (subst region_fixed[OF s], rule q)
  have t: "p\<in>saturated(P,r,A)" by (unfold saturated_def, rule perp_down[OF a p m e[unfolded saturated_def]])
  then show "p\<in>A" by (simp only: region_fixed[OF s])
qed

subsection \<open>Meets and arbitrary joins of regions\<close>

lemma perp_disjoint:
  assumes a: "request_order(P,r)"
  shows "A \<inter> perpendicular(P,r,A)=0"
proof (rule equals0I)
  fix p assume p: "p\<in>A\<inter>perpendicular(P,r,A)"
  have h: "p\<in>P" using p unfolding perpendicular_def by blast
  show False using p together_refl[OF a h] unfolding perpendicular_def by blast
qed

lemma perp_top:
  assumes a: "request_order(P,r)"
  shows "perpendicular(P,r,P)=0"
  using perp_sub[where P=P and r=r and A=P] perp_disjoint[OF a, of P] by blast

lemma bottom_region:
  assumes a: "request_order(P,r)"
  shows "0\<in>regions(P,r)"
  using perp_region[where P=P and A=P and r=r, OF subset_refl] by (simp only: perp_top[OF a])

lemma top_region: "P\<in>regions(P,r)"
  unfolding regions_def by (rule CollectI[OF PowI[OF subset_refl]], rule equalityI, rule sat_sub, rule sat_inc[OF subset_refl])

lemma meet_region:
  assumes a: "A\<in>regions(P,r)" and b: "B\<in>regions(P,r)"
  shows "A\<inter>B\<in>regions(P,r)"
proof -
  have s: "A\<inter>B\<subseteq>P" using region_sub[OF a] by blast
  have y: "saturated(P,r,A\<inter>B)\<subseteq>A\<inter>B"
    by (rule Int_greatest, rule least_region[OF a Int_lower1], rule least_region[OF b Int_lower2])
  show ?thesis by (unfold regions_def, rule CollectI[OF PowI[OF s]], rule equalityI[OF y sat_inc[OF s]])
qed

lemma complement_top:
  assumes a: "request_order(P,r)" and s: "A\<in>regions(P,r)"
  shows "saturated(P,r,A\<union>perpendicular(P,r,A))=P"
proof -
  have i: "perpendicular(P,r,A\<union>perpendicular(P,r,A))\<subseteq>perpendicular(P,r,A)" by (rule perp_anti, blast)
  have j: "perpendicular(P,r,A\<union>perpendicular(P,r,A))\<subseteq>A"
    using perp_anti[of "perpendicular(P,r,A)" "A\<union>perpendicular(P,r,A)" P r, OF Un_upper2] by (simp only: region_fixed[OF s, unfolded saturated_def])
  have e: "perpendicular(P,r,A\<union>perpendicular(P,r,A))=0" using i j perp_disjoint[OF a, of A] by blast
  show ?thesis by (subst saturated_def, subst e, unfold perpendicular_def, blast)
qed

definition region_sup :: "[i,i,i,i]\<Rightarrow>o" where
  "region_sup(C,H,S,A) \<equiv> H\<subseteq>C \<and> A\<in>C \<and> (\<forall>T\<in>H. T\<subseteq>A) \<and>
    (\<forall>V\<in>C. (\<forall>T\<in>H. T\<subseteq>V) \<longrightarrow> A\<subseteq>V) \<and> A\<subseteq>S"

lemma join_region:
  assumes h: "H\<subseteq>regions(P,r)"
  shows "region_sup(regions(P,r),H,P,saturated(P,r,\<Union>H))"
proof -
  have k: "\<Union>H\<subseteq>P" using h by (blast dest: region_sub)
  have s: "\<forall>T\<in>H. T\<subseteq>saturated(P,r,\<Union>H)" using sat_inc[OF k, where r=r] by blast
  have t: "\<forall>V\<in>regions(P,r). (\<forall>T\<in>H. T\<subseteq>V) \<longrightarrow> saturated(P,r,\<Union>H)\<subseteq>V"
    by (intro ballI impI, rule least_region, assumption, blast)
  show ?thesis unfolding region_sup_def by (intro conjI h sat_region s t sat_sub)
qed

lemma regular_density:
  assumes a: "request_order(P,r)" and s: "D\<subseteq>regions(P,r)"
      and p: "p\<in>saturated(P,r,\<Union>D)" and z: "z\<in>P" and b: "\<langle>z,p\<rangle>\<in>r"
  shows "\<exists>v\<in>\<Union>D. \<langle>v,z\<rangle>\<in>r"
proof -
  have t: "together(P,r,p,z)" by (rule together_sym[OF below_together[OF a z b]])
  have y: "z\<notin>perpendicular(P,r,\<Union>D)" using p t unfolding saturated_def by (subst (asm) perpendicular_def, blast)
  obtain q where q: "q\<in>\<Union>D" and h: "together(P,r,z,q)" using y z unfolding perpendicular_def by blast
  obtain A where d: "A\<in>D" and e: "q\<in>A" using q by blast
  obtain v where v: "v\<in>P" and j: "\<langle>v,z\<rangle>\<in>r" and k: "\<langle>v,q\<rangle>\<in>r" using h unfolding together_def by blast
  have m: "v\<in>A" by (rule region_down[OF a subsetD[OF s d] v k e])
  show ?thesis by (rule bexI[OF _ UnionI[OF d m]], rule j)
qed

lemma distribute_region:
  assumes a: "request_order(P,r)" and s: "D\<subseteq>regions(P,r)" and t: "A\<in>regions(P,r)"
  shows "A\<inter>saturated(P,r,\<Union>D)=saturated(P,r,A\<inter>\<Union>D)"
proof (rule equalityI, rule subsetI)
  fix p assume k: "p\<in>A\<inter>saturated(P,r,\<Union>D)"
  have h: "p\<in>A" and b: "p\<in>saturated(P,r,\<Union>D)" using k by blast+
  have l: "p\<in>P" by (rule subsetD[OF region_sub[OF t] h])
  show "p\<in>saturated(P,r,A\<inter>\<Union>D)"
  proof (unfold saturated_def, subst perpendicular_def, rule CollectI[OF l], intro ballI notI)
    fix q assume q: "q\<in>perpendicular(P,r,A\<inter>\<Union>D)" and n: "together(P,r,p,q)"
    obtain z where z: "z\<in>P" and j: "\<langle>z,p\<rangle>\<in>r" and e: "\<langle>z,q\<rangle>\<in>r" using n unfolding together_def by blast
    obtain v where v: "v\<in>\<Union>D" and y: "\<langle>v,z\<rangle>\<in>r" using regular_density[OF a s b z j] by blast
    have m: "v\<in>P" using v s by (blast dest: region_sub)
    have x: "v\<in>A" by (rule region_down[OF a t m y region_down[OF a t z j h]])
    have r: "v\<in>perpendicular(P,r,A\<inter>\<Union>D)" by (rule perp_down[OF a m y perp_down[OF a z e q]])
    show False using r v x perp_disjoint[OF a, of "A\<inter>\<Union>D"] by blast
  qed
next
  have m: "saturated(P,r,A\<inter>\<Union>D)\<subseteq>A" by (rule least_region[OF t Int_lower1])
  have y: "saturated(P,r,A\<inter>\<Union>D)\<subseteq>saturated(P,r,\<Union>D)" by (rule sat_mono[OF Int_lower2])
  show "saturated(P,r,A\<inter>\<Union>D)\<subseteq>A\<inter>saturated(P,r,\<Union>D)" by (rule Int_greatest[OF m y])
qed

subsection \<open>A complete Boolean algebra presented by subsets\<close>

text \<open>Intersection gives the meet. Arbitrary joins are least upper
  bounds under inclusion. They need not be set theoretic unions.
  We check complementation and the distribution of intersection
  over every such join.\<close>

definition region_algebra :: "[i,i]\<Rightarrow>o" where
  "region_algebra(P,C) \<equiv> P\<noteq>0 \<and> C\<subseteq>Pow(P) \<and> P\<in>C \<and> 0\<in>C \<and>
      (\<forall>A\<in>C. \<forall>B\<in>C. A\<inter>B\<in>C) \<and>
      (\<forall>A\<in>C. \<exists>B\<in>C. A\<inter>B=0 \<and> region_sup(C,{A,B},P,P)) \<and>
      (\<forall>D\<in>Pow(C). \<exists>S\<in>C. region_sup(C,D,P,S) \<and>
        (\<forall>A\<in>C. region_sup(C,{A\<inter>T. T\<in>D},P,A\<inter>S)))"

lemma region_complement:
  assumes a: "request_order(P,r)" and t: "A\<in>regions(P,r)"
  shows "\<exists>B\<in>regions(P,r). A\<inter>B=0 \<and> region_sup(regions(P,r),{A,B},P,P)"
proof -
  let ?B = "perpendicular(P,r,A)"
  have b: "?B\<in>regions(P,r)" by (rule perp_region[OF region_sub[OF t]])
  have u: "{A,?B}\<subseteq>regions(P,r)" using t b by blast
  have e: "\<Union>{A,?B}=A\<union>?B" by blast
  have h: "region_sup(regions(P,r),{A,?B},P,P)"
    using join_region[OF u] by (simp only: e complement_top[OF a t])
  show ?thesis by (rule bexI[OF _ b], rule conjI[OF perp_disjoint[OF a] h])
qed

lemma distribution_all:
  assumes a: "request_order(P,r)" and d: "D\<subseteq>regions(P,r)" and t: "A\<in>regions(P,r)"
  shows "region_sup(regions(P,r),{A\<inter>T. T\<in>D},P,A\<inter>saturated(P,r,\<Union>D))"
proof -
  have j: "{A\<inter>T. T\<in>D}\<subseteq>regions(P,r)" by (rule subsetI, erule RepFunE, hypsubst, rule meet_region[OF t], erule subsetD[OF d])
  have e: "\<Union>{A\<inter>T. T\<in>D}=A\<inter>\<Union>D" by blast
  show ?thesis using join_region[OF j] by (simp only: e distribute_region[OF a d t])
qed

theorem complete_algebra:
  assumes a: "request_order(P,r)"
  shows "region_algebra(P,regions(P,r))"
proof -
  have v: "P\<noteq>0" by (rule conjunct1[OF a[unfolded request_order_def]])
  have s: "regions(P,r)\<subseteq>Pow(P)" by (unfold regions_def, blast)
  show ?thesis
  proof (unfold region_algebra_def, intro conjI ballI v s top_region bottom_region[OF a])
    fix A B assume t: "A\<in>regions(P,r)" and u: "B\<in>regions(P,r)"
    show "A\<inter>B\<in>regions(P,r)" by (rule meet_region[OF t u])
  next
    fix A assume t: "A\<in>regions(P,r)"
    show "\<exists>B\<in>regions(P,r). A\<inter>B=0 \<and> region_sup(regions(P,r),{A,B},P,P)" by (rule region_complement[OF a t])
  next
    fix D assume d: "D\<in>Pow(regions(P,r))"
    show "\<exists>S\<in>regions(P,r). region_sup(regions(P,r),D,P,S) \<and>
       (\<forall>A\<in>regions(P,r). region_sup(regions(P,r),{A\<inter>T. T\<in>D},P,A\<inter>S))"
      by (rule bexI[OF _ sat_region[where A="\<Union>D"]], rule conjI[OF join_region[OF PowD[OF d]]],
          intro ballI, erule distribution_all[OF a PowD[OF d]])
  qed
qed

subsection \<open>Countable chain condition for positive elements\<close>

definition incl_order :: "i\<Rightarrow>i" where
  "incl_order(C) \<equiv> {z\<in>C\<times>C. fst(z)\<subseteq>snd(z)}"

definition positives :: "[i,i]\<Rightarrow>i" where
  "positives(P,r) \<equiv> regions(P,r)-{0}"

definition principal_part :: "[i,i,i]\<Rightarrow>i" where
  "principal_part(P,r,p) \<equiv> saturated(P,r,{p})"

lemma below_part: "\<langle>p,q\<rangle>\<in>incl_order(C) \<longleftrightarrow> p\<in>C \<and> q\<in>C \<and> p\<subseteq>q" by (simp add: incl_order_def)
lemma pos_iff: "A\<in>positives(P,r) \<longleftrightarrow> A\<in>regions(P,r) \<and> A\<noteq>0" by (simp add: positives_def)
lemma pos_region: "A\<in>positives(P,r) \<Longrightarrow> A\<in>regions(P,r)" by (simp add: pos_iff)
lemma pos_sub: "A\<in>positives(P,r) \<Longrightarrow> A\<subseteq>P" by (drule pos_region, erule region_sub)
lemma pos_live: "A\<in>positives(P,r) \<Longrightarrow> A\<noteq>0" by (simp add: pos_iff)
lemma pos_order:
  assumes h: "request_order(P,r)"
  shows "request_order(positives(P,r),incl_order(positives(P,r)))"
proof -
  let ?C = "positives(P,r)"
  have i: "P\<in>?C" by (simp add: pos_iff top_region conjunct1[OF h[unfolded request_order_def]])
  have y: "?C\<noteq>0" using i by blast
  have v: "incl_order(?C)\<subseteq>?C\<times>?C" unfolding incl_order_def by blast
  show ?thesis by (unfold request_order_def, rule conjI[OF y conjI[OF v]], simp only: below_part, blast)
qed

lemma principal_here:
  assumes p: "p\<in>P"
  shows "p\<in>principal_part(P,r,p)"
  by (unfold principal_part_def, rule subsetD[OF sat_inc], use p in auto)
lemma principal_positive:
  assumes p: "p\<in>P"
  shows "principal_part(P,r,p)\<in>positives(P,r)"
  by (unfold pos_iff, rule conjI, unfold principal_part_def, rule sat_region,
     use principal_here[OF p, where r=r] in \<open>unfold principal_part_def, blast\<close>)
lemma principal_below:
  assumes a: "A\<in>positives(P,r)" and p: "p\<in>A"
  shows "principal_part(P,r,p)\<subseteq>A"
  by (unfold principal_part_def, rule least_region[OF pos_region[OF a]], use p in blast)

lemma common_part:
  assumes a: "A\<in>positives(P,r)" and b: "B\<in>positives(P,r)"
      and p: "p\<in>A" and q: "p\<in>B"
  shows "together(positives(P,r),incl_order(positives(P,r)),A,B)"
proof -
  have j: "A\<inter>B\<in>positives(P,r)" by (unfold pos_iff, rule conjI[OF meet_region[OF pos_region[OF a] pos_region[OF b]]],
    use p q in blast)
  show ?thesis unfolding together_def by (rule bexI[OF _ j], simp add: below_part j a b Int_lower1 Int_lower2)
qed

definition part_request :: "[i,i,i]\<Rightarrow>i" where
  "part_request(P,r,D) \<equiv> {A\<in>positives(P,r). \<exists>p\<in>D. A\<subseteq>principal_part(P,r,p)}"

lemma part_is_dense:
  assumes a: "request_order(P,r)" and d: "req_dense(P,r,D)"
  shows "req_dense(positives(P,r),incl_order(positives(P,r)),part_request(P,r,D))"
proof (unfold req_dense_def, intro conjI ballI)
  show "part_request(P,r,D)\<subseteq>positives(P,r)" unfolding part_request_def by blast
  fix A assume t: "A\<in>positives(P,r)"
  obtain p where p: "p\<in>A" by (rule not_emptyE[OF pos_live[OF t]])
  obtain q where q: "q\<in>D" and h: "\<langle>q,p\<rangle>\<in>r"
    using bspec[OF conjunct2[OF d[unfolded req_dense_def]] subsetD[OF pos_sub[OF t] p]] by blast
  have k: "q\<in>P" using d q unfolding req_dense_def by blast
  have j: "q\<in>A" by (rule region_down[OF a pos_region[OF t] k h p])
  have i: "principal_part(P,r,q)\<in>part_request(P,r,D)"
    by (unfold part_request_def, rule CollectI[OF principal_positive[OF k]], rule bexI[OF _ q], rule subset_refl)
  show "\<exists>V\<in>part_request(P,r,D). \<langle>V,A\<rangle>\<in>incl_order(positives(P,r))"
    by (rule bexI[OF _ i], simp add: below_part principal_positive[OF k] t principal_below[OF t j])
qed

lemma overlap_parts:
  assumes a: "request_order(P,r)" and p: "p\<in>P" and q: "q\<in>P"
      and v: "u\<in>principal_part(P,r,p)" and w: "u\<in>principal_part(P,r,q)"
  shows "together(P,r,p,q)"
proof (rule ccontr)
  assume n: "\<not>together(P,r,p,q)"
  have i: "p\<in>perpendicular(P,r,{q})" by (unfold perpendicular_def, rule CollectI[OF p], use n in auto)
  have y: "perpendicular(P,r,{q})\<in>regions(P,r)" by (rule perp_region, use q in auto)
  have t: "principal_part(P,r,p)\<subseteq>perpendicular(P,r,{q})"
    by (unfold principal_part_def, rule least_region[OF y], use i in blast)
  have j: "u\<in>perpendicular(P,r,{q})" by (rule subsetD[OF t v])
  have k: "u\<in>perpendicular(P,r,perpendicular(P,r,{q}))" using w unfolding principal_part_def saturated_def .
  show False using j k perp_disjoint[OF a, of "perpendicular(P,r,{q})"] by blast
qed

lemma parts_open: "req_open(positives(P,r),incl_order(positives(P,r)),part_request(P,r,D))"
  by (unfold req_open_def, intro ballI impI, simp only: below_part part_request_def, blast)

definition separative_order :: "[i,i]\<Rightarrow>o" where
  "separative_order(P,r) \<equiv> \<forall>p\<in>P. \<forall>q\<in>P. \<langle>p,q\<rangle>\<notin>r \<longrightarrow>
    (\<exists>u\<in>P. \<langle>u,p\<rangle>\<in>r \<and> \<not>together(P,r,u,q))"

definition predense :: "[i,i,i]\<Rightarrow>o" where
  "predense(P,r,D) \<equiv> D\<subseteq>P \<and> (\<forall>x\<in>P. \<exists>y\<in>D. together(P,r,x,y))"

lemma principal_reflects:
  assumes a: "request_order(P,r)" and s: "separative_order(P,r)"
    and p: "p\<in>P" and u: "u\<in>principal_part(P,r,p)"
  shows "\<langle>u,p\<rangle>\<in>r"
proof (rule ccontr)
  assume h: "\<langle>u,p\<rangle>\<notin>r"
  have v: "u\<in>P" by (rule subsetD[OF pos_sub[OF principal_positive[OF p]] u])
  obtain w where w: "w\<in>P" and k: "\<langle>w,u\<rangle>\<in>r" and b: "\<not>together(P,r,w,p)"
    using mp[OF bspec[OF bspec[OF s[unfolded separative_order_def] v] p] h] by blast
  have l: "w\<in>principal_part(P,r,p)" by (rule region_down[OF a pos_region[OF principal_positive[OF p]] w k u])
  show False by (rule notE[OF b overlap_parts[OF a w p principal_here[OF w] l]])
qed

end
