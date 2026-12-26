theory Ordered_Span
 imports Hamel_Coordinates Enumeration
begin

context vector_ops
begin

section \<open>Every well-orderable spanning family contains a basis\<close>

text \<open>Work with ordinary finite linear combinations. Repeated
generators have already been combined in the coefficient word.\<close>

definition spanned :: "i\<Rightarrow>i" where
  "spanned(S) \<equiv> {expansion(S,c). c\<in>smallv(S)}"

lemma span_vector: "S\<subseteq>V \<Longrightarrow> spanned(S)\<subseteq>V"
  unfolding spanned_def by (blast intro: expand_in)
lemma span_origin: "org\<in>spanned(S)"
  unfolding spanned_def by (rule RepFun_eqI[OF _ sv_null], rule sym[OF expand_zero])
lemma span_sub: "S\<subseteq>V \<Longrightarrow> S\<subseteq>spanned(S)"
  unfolding spanned_def by (rule subsetI, rule RepFun_eqI[OF _ sv_unit], rule sym, rule expand_unit, assumption+)

lemma span_add:
  assumes s: "S\<subseteq>V" and u: "x\<in>spanned(S)" and v: "y\<in>spanned(S)"
  shows "x+\<^sub>vy\<in>spanned(S)"
proof -
  obtain c where c: "c\<in>smallv(S)" and e: "x=expansion(S,c)" using u unfolding spanned_def by blast
  obtain d where d: "d\<in>smallv(S)" and f: "y=expansion(S,d)" using v unfolding spanned_def by blast
  show ?thesis unfolding spanned_def by (rule RepFun_eqI[OF _ sv_p[OF c d]], simp only: e f expand_plus[OF s c d])
qed

lemma span_act:
  assumes s: "S\<subseteq>V" and a: "k\<in>K" and u: "x\<in>spanned(S)"
  shows "k*\<^sub>vx\<in>spanned(S)"
proof -
  obtain c where c: "c\<in>smallv(S)" and e: "x=expansion(S,c)" using u unfolding spanned_def by blast
  show ?thesis unfolding spanned_def by (rule RepFun_eqI[OF _ sv_m[OF a c]], simp only: e expand_scale[OF s a c])
qed

lemma span_over:
  assumes s: "S\<subseteq>V" and b: "B\<subseteq>V" and c: "c\<in>B -> K" and t: "T\<in>Fin(B)" and g: "T\<subseteq>spanned(S)"
  shows "lincomb(c,T)\<in>spanned(S)" using t g
proof (induct T rule: Fin_induct)
  case 0
  show ?case by (simp only: initial_sum span_origin)
next
  case (cons x T)
  have x: "x\<in>spanned(S)" and u: "T\<subseteq>spanned(S)" using cons.prems by blast+
  show ?case by (subst lincomb_cons[OF b c cons.hyps(1-3)], rule span_add[OF s span_act[OF s v_at[OF c cons.hyps(1)] x] cons.hyps(4)[OF u]])
qed

lemma span_idem:
  assumes s: "S\<subseteq>V" and b: "B\<subseteq>V" and h: "B\<subseteq>spanned(S)"
  shows "spanned(B)\<subseteq>spanned(S)"
proof (unfold spanned_def[of B], rule subsetI, erule RepFunE, hypsubst)
  fix c assume c: "c\<in>smallv(B)"
  show "expansion(B,c)\<in>spanned(S)"
    by (rule span_over[OF s b sv_fun[OF c] sv_on[OF c] subset_trans[OF vs_in h]])
qed



definition earlier :: "[i,i,i]\<Rightarrow>i" where
  "earlier(A,r,x) \<equiv> {y\<in>A. \<langle>y,x\<rangle>\<in>r}"

definition retained :: "[i,i]\<Rightarrow>i" where
  "retained(A,r) \<equiv> {x\<in>A. x\<notin>spanned(earlier(A,r,x))}"

lemma retained_sub: "retained(A,r)\<subseteq>A" unfolding retained_def by blast
lemma earlier_sub: "earlier(A,r,x)\<subseteq>A" unfolding earlier_def by blast

lemma retain_span:
  assumes s: "A\<subseteq>V" and w: "well_ord(A,r)"
  shows "A\<subseteq>spanned(retained(A,r))"
proof (rule subsetI, erule wf_on_induct[OF well_ord_is_wf[OF w]])
  fix x assume a: "x\<in>A" and ih: "\<And>y. \<lbrakk>y\<in>A; \<langle>y,x\<rangle>\<in>r\<rbrakk> \<Longrightarrow> y\<in>spanned(retained(A,r))"
  note b=subset_trans[OF retained_sub[of A r] s]
  have h: "earlier(A,r,x)\<subseteq>spanned(retained(A,r))"
    unfolding earlier_def by (blast intro: ih)
  show "x\<in>spanned(retained(A,r))"
  proof (cases "x\<in>spanned(earlier(A,r,x))")
    case True
    show ?thesis by (rule subsetD[OF span_idem[OF b subset_trans[OF earlier_sub s] h] True])
  next
    case False
    then have "x\<in>retained(A,r)" unfolding retained_def using a by blast
    thus ?thesis by (rule subsetD[OF span_sub[OF b]])
  qed
qed

lemma solve_span:
  assumes s: "S\<subseteq>V" and x: "x\<in>V" and a: "a\<in>K" and n: "a\<noteq>z0" and b: "y\<in>spanned(S)" and h: "a*\<^sub>vx+\<^sub>vy=org"
  shows "x\<in>spanned(S)"
proof -
  note y=subsetD[OF span_vector[OF s] b] and z=scale_closed[OF a x]
  obtain k where k: "k\<in>K" and e: "k*\<^sub>ka=u1" using km_solve[OF a n k1] by blast
  have q: "negK(u1)*\<^sub>vy=a*\<^sub>vx"
  proof -
    have "negK(u1)*\<^sub>vy=(a*\<^sub>vx+\<^sub>vy)+\<^sub>v(negK(u1)*\<^sub>vy)" by (simp only: h origin_add[OF scale_closed[OF kneg[OF k1] y]])
    also have "...=a*\<^sub>vx" by (simp only: sum_assoc[OF z y scale_closed[OF kneg[OF k1] y]] add_opp[OF y] add_origin[OF z])
    finally show ?thesis .
  qed
  show ?thesis using span_act[OF s k span_act[OF s kneg[OF k1] b]]
    by (simp only: q act_assoc[OF k a x,symmetric] e act_one[OF x])
qed


lemma retain_independent:
  assumes s: "A\<subseteq>V" and w: "well_ord(A,r)" and d: "B=retained(A,r)"
    and c: "c\<in>smallv(B)" and h: "expansion(B,c)=org"
  shows "vsupp(B,c)=0"
proof (rule ccontr)
  let ?T="vsupp(B,c)"
  assume n: "?T\<noteq>0"
  have b: "B\<subseteq>A" by (subst d, rule retained_sub)
  note t=subset_trans[OF vs_in[of B c] b]
  note q=Finite_well_ord_converse[OF sv_fin[OF c] well_ord_subset[OF w t]]
  obtain x where p: "first(x,?T,converse(r))" using well_ord_imp_ex1_first[OF q subset_refl n] by blast
  have x: "x\<in>?T" and f: "?T-{x}\<subseteq>earlier(A,r,x)" using p t unfolding first_def earlier_def by blast+
  note xb=subsetD[OF vs_in x] and u=subset_trans[OF b s]
  have free: "x\<notin>spanned(earlier(A,r,x))" using xb unfolding d retained_def by blast
  note v=sv_fun[OF c]
  have j: "?T-{x}\<in>Fin(B)" by (rule Finite_Fin[OF Finite_Diff[OF sv_fin[OF c]]], use vs_in[of B c] in blast)
  note e=subset_trans[OF earlier_sub[of A r x] s]
  have g: "lincomb(c,?T-{x})\<in>spanned(earlier(A,r,x))"
    by (rule span_over[OF e u v j subset_trans[OF f span_sub[OF e]]])
  have m: "c`x*\<^sub>vx+\<^sub>vlincomb(c,?T-{x})=org"
    by (subst lincomb_cons[OF u v xb j,symmetric], blast, simp only: cons_Diff[OF x] h)
  show False by (rule notE[OF free solve_span[OF e subsetD[OF u xb] v_at[OF v xb] _ g m]],
                 use x in \<open>simp add: vsupp_def\<close>)
qed

theorem retained_basis:
  assumes s: "A\<subseteq>V" and w: "well_ord(A,r)" and a: "V\<subseteq>spanned(A)"
  shows "hamel(V,org,P,R,retained(A,r))"
proof -
  let ?B="retained(A,r)"
  note b=subset_trans[OF retained_sub[of A r] s]
  note full=subset_trans[OF a span_idem[OF b s retain_span[OF s w]]]
  show ?thesis
  proof (unfold hamel_def, rule conjI[OF b], rule ballI)
    fix x assume x: "x\<in>V"
    obtain c where c: "c\<in>smallv(?B)" and e: "expansion(?B,c)=x"
      using subsetD[OF full x] unfolding spanned_def by blast
    show "\<exists>!c. c\<in>smallv(?B) \<and> expansion(?B,c)=x"
    proof (rule ex1I[where a=c], rule conjI[OF c e])
      fix d assume h: "d\<in>smallv(?B) \<and> expansion(?B,d)=x"
      note d=conjunct1[OF h]
      have z: "expansion(?B,vdiff(?B,d,c))=org"
        by (simp only: expand_diff[OF b d c] conjunct2[OF h] e vsubtraction_def add_opp[OF x])
      have y: "{i\<in>?B. d`i\<noteq>c`i}=0" using retain_independent[OF s w refl sv_d[OF d c] z]
        by (simp only: vs_diff[OF sv_fun[OF d] sv_fun[OF c]])
      show "d=c" by (rule fun_extension[OF sv_fun[OF d] sv_fun[OF c]], use y in blast)
    qed
  qed
qed

end

end
