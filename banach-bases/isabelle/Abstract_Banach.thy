theory Abstract_Banach
 imports Point_Operations Banach_Premise
begin

context real_field
begin
section \<open>Abstract real Banach spaces\<close>

text \<open>V is the set of vectors. The symbols o, P, R and N denote
the origin, addition, scalar multiplication and norm, respectively.\<close>

definition banach :: "[i,i,i,i,i]\<Rightarrow>o" where
  "banach(V,o,P,R,N) \<equiv> vector_structure(V,o,P,R) \<and>
    normed(V,o,\<lambda>x y. P`\<langle>x,y\<rangle>,\<lambda>a x. R`\<langle>a,x\<rangle>,N) \<and> completeV(V,\<lambda>x y. vsubtraction(P,R,x,y),N)"

definition banach_bases :: o where
  "banach_bases \<equiv> (\<forall>V o P R N. banach(V,o,P,R,N) \<longrightarrow> \<not>finite_dimension(V,o,P,R) \<longrightarrow>
        (\<exists>B. hamel(V,o,P,R,B)))"

definition linearly_orderable_bases :: o where
  "linearly_orderable_bases \<equiv> (\<forall>V o P R N. banach(V,o,P,R,N) \<longrightarrow> \<not>finite_dimension(V,o,P,R) \<longrightarrow>
        (\<exists>B r. hamel(V,o,P,R,B) \<and> tot_ord(B,r)))"

definition well_orderable_bases :: o where
  "well_orderable_bases \<equiv> (\<forall>V o P R N. banach(V,o,P,R,N) \<longrightarrow>
        (\<exists>B r. hamel(V,o,P,R,B) \<and> well_ord(B,r)))"

lemmas five_all=spec[OF spec[OF spec[OF spec[OF spec]]]]

lemma bases_spec:
  assumes h: "banach_bases" and v: "banach(V,o,P,R,N)"
  shows "\<exists>B. hamel(V,o,P,R,B)"
proof (cases "finite_dimension(V,o,P,R)")
  case True
  then show ?thesis unfolding finite_dimension_def by blast
next
  case False
  show ?thesis by (rule mp[OF mp[OF five_all[OF h[unfolded banach_bases_def]] v] False])
qed

lemma ordered_implies_bases:
  assumes h: "linearly_orderable_bases"
  shows "banach_bases"
proof (unfold banach_bases_def, intro allI impI)
  fix V o P R N assume v: "banach(V,o,P,R,N)" and d: "\<not>finite_dimension(V,o,P,R)"
  have "\<exists>B r. hamel(V,o,P,R,B) \<and> tot_ord(B,r)" by (rule mp[OF mp[OF five_all[OF h[unfolded linearly_orderable_bases_def]] v] d])
  thus "\<exists>B. hamel(V,o,P,R,B)" by blast
qed

lemma wo_implies_ordered:
  assumes h: "well_orderable_bases"
  shows "linearly_orderable_bases"
proof (unfold linearly_orderable_bases_def, intro allI impI)
  fix V o P R N assume v: "banach(V,o,P,R,N)" and d: "\<not>finite_dimension(V,o,P,R)"
  have "\<exists>B r. hamel(V,o,P,R,B) \<and> well_ord(B,r)" by (rule mp[OF five_all[OF h[unfolded well_orderable_bases_def]] v])
  thus "\<exists>B r. hamel(V,o,P,R,B) \<and> tot_ord(B,r)" unfolding well_ord_def by blast
qed

lemma point_banach:
  assumes a: "banach_on(I,V,N)"
  shows "banach(V,nullv(I),point_add(I,V),point_mul(I,V),N)"
proof -
  note s=conjunct1[OF a[unfolded banach_on_def]]
    and n=conjunct1[OF conjunct2[OF a[unfolded banach_on_def]]]
    and c=conjunct2[OF conjunct2[OF a[unfolded banach_on_def]]]
  let ?P="point_add(I,V)" and ?R="point_mul(I,V)"
  let ?D="\<lambda>x y. vsubtraction(?P,?R,x,y)"
  have t: "normed(V,nullv(I),\<lambda>x y. ?P`\<langle>x,y\<rangle>,\<lambda>a x. ?R`\<langle>a,x\<rangle>,N)"
    using n unfolding normed_def by (simp add: point_add_at point_mul_at)
  have f: "completeV(V,?D,N)"
  proof (unfold completeV_def, intro ballI impI)
    fix u assume u: "u\<in>nat -> V" and h: "cauchyV(?D,N,u)"
    have k: "cauchyV(\<lambda>x y. vdiff(I,x,y),N,u)"
      using h unfolding cauchyV_def by (simp add: point_minus_at[OF s] apply_type[OF u])
    obtain y where y: "y\<in>V" and e: "tendsV(\<lambda>x y. vdiff(I,x,y),N,u,y)"
      using mp[OF bspec[OF c[unfolded completeV_def] u] k] by blast
    have q: "tendsV(?D,N,u,y)" using e unfolding tendsV_def late_def
      by (simp add: point_minus_at[OF s _ y] apply_type[OF u])
    show "\<exists>x\<in>V. tendsV(?D,N,u,x)" by (rule bexI[where x=y], rule q, rule y)
  qed
  show ?thesis unfolding banach_def by (rule conjI[OF point_structure[OF s] conjI[OF t f]])
qed

theorem abstract_to_function_bases:
  assumes h: "banach_bases"
  shows "function_bases"
proof (unfold function_bases_def, intro allI impI)
  fix I V N assume a: "banach_on(I,V,N)"
  obtain B where b: "hamel(V,nullv(I),point_add(I,V),point_mul(I,V),B)"
    using bases_spec[OF h point_banach[OF a]] by blast
  show "free_on(I,V)" by (rule point_free[OF conjunct1[OF a[unfolded banach_on_def]] b])
qed


end

end
