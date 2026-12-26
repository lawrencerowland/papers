theory Signed_Levels
 imports Rational_Digits Finite_Levels Point_Space
begin

context real_field
begin
section \<open>Coding functions with finite positive cuts\<close>

abbreviation digits where "digits \<equiv> (nat\<times>nat)+(nat\<times>nat)"
definition signed_bits :: "i\<Rightarrow>i" where
  "signed_bits(x) \<equiv> tagged(positive_bits(x),positive_bits(negK(x)))"
definition field_code :: i where
  "field_code \<equiv> (\<lambda>x\<in>K. signed_bits(x))"

lemma digits_order: "wo_set(digits)" by (rule wo_sum, (rule wo_pair, rule wo_nat, rule wo_nat)+)
lemma signed_bits_at: "x\<in>K \<Longrightarrow> field_code`x=signed_bits(x)" unfolding field_code_def by simp
lemma signed_bits_zero: "field_code`z0=0"
  by (simp add: signed_bits_at signed_bits_def bits_empty tagged_def)
lemma signed_bits_type: "signed_bits(x)\<in>Pow(digits)"
  unfolding signed_bits_def by (rule tagged_type, unfold positive_bits_def, blast+)

lemma bits_diff:
  assumes h: "x<\<^sub>ky"
  shows "signed_bits(x)\<noteq>signed_bits(y)"
proof
  assume same: "signed_bits(x)=signed_bits(y)"
  note u=tagged_eq[OF same[unfolded signed_bits_def]]
  show False
  proof (cases "z0<\<^sub>ky")
    case True
    show False by (rule notE[OF bits_separate[OF h True] conjunct1[OF u]])
  next
    case False
    have p: "z0<\<^sub>knegK(x)" by (rule kt_neg_zero[OF kt_kr[OF h kr_not[OF k0 ktr[OF h] False]]])
    show False by (rule notE[OF bits_separate[OF kt_neg[OF h] p]], rule sym, rule conjunct2[OF u])
  qed
qed

lemma signed_inj: "field_code\<in>inj(K,Pow(digits))"
proof (unfold inj_def, rule CollectI)
  show "field_code\<in>K -> Pow(digits)" unfolding field_code_def by (rule lam_type, rule signed_bits_type)
  show "\<forall>x\<in>K. \<forall>y\<in>K. field_code`x=field_code`y \<longrightarrow> x=y"
  proof (intro ballI impI)
    fix x y assume x: "x\<in>K" and y: "y\<in>K" and eq: "field_code`x=field_code`y"
    have h: "signed_bits(x)=signed_bits(y)" using eq by (simp only: signed_bits_at[OF x] signed_bits_at[OF y])
    show "x=y" by (rule kr_anti, rule kr_not[OF y x], rule notI, rule notE[OF _ sym[OF h]],
       rule bits_diff, assumption, rule kr_not[OF x y], rule notI, rule notE[OF _ h], rule bits_diff, assumption)
  qed
qed

definition small_cuts :: "[i,i]\<Rightarrow>o" where
  "small_cuts(X,v) \<equiv> \<forall>\<epsilon>\<in>K. z0<\<^sub>k\<epsilon> \<longrightarrow> Finite({i\<in>X. \<epsilon><\<^sub>kmag(v`i)})"

lemma cut_finite:
  "\<lbrakk>small_cuts(X,v); z0<\<^sub>kd\<rbrakk> \<Longrightarrow> Finite({i\<in>X. d<\<^sub>kmag(v`i)})"
  unfolding small_cuts_def by (blast dest: ktr)

lemma cut_bound:
  assumes v: "v\<in>X -> K" and c: "small_cuts(X,v)" and p: "p\<in>nat\<times>nat"
  shows "level(X,field_code,v,Inl(p))\<in>Fin(X)" "level(X,field_code,v,Inr(p))\<in>Fin(X)"
proof -
  let ?d="fraction(fst(p),snd(p))"
  let ?S="{i\<in>X. ?d<\<^sub>kmag(v`i)}"
  have f: "?S\<in>Fin(X)" by (rule Finite_Fin[OF cut_finite[OF c fraction_pos[OF fst_type[OF p] snd_type[OF p]]]], blast)
  have a: "level(X,field_code,v,Inl(p))\<subseteq>?S"
  proof (unfold level_def, rule subsetI, erule CollectE)
    fix i assume i: "i\<in>X" and h: "Inl(p)\<in>field_code`(v`i)"
    note t=v_at[OF v i]
    have b: "p\<in>positive_bits(v`i)" using h by (simp only: signed_bits_at[OF t] signed_bits_def tagged_left)
    have d: "?d<\<^sub>kv`i" using b unfolding positive_bits_def by blast
    show "i\<in>?S" by (rule CollectI[OF i], rule kt_kr[OF d mag_self[OF t]])
  qed
  have b: "level(X,field_code,v,Inr(p))\<subseteq>?S"
  proof (unfold level_def, rule subsetI, erule CollectE)
    fix i assume i: "i\<in>X" and h: "Inr(p)\<in>field_code`(v`i)"
    note t=v_at[OF v i]
    have b: "p\<in>positive_bits(negK(v`i))" using h by (simp only: signed_bits_at[OF t] signed_bits_def tagged_right)
    have d: "?d<\<^sub>knegK(v`i)" using b unfolding positive_bits_def by blast
    show "i\<in>?S" by (rule CollectI[OF i], rule kt_kr[OF d mag_opposite[OF t]])
  qed
  show "level(X,field_code,v,Inl(p))\<in>Fin(X)" by (rule Fin_subset[OF a f])
  show "level(X,field_code,v,Inr(p))\<in>Fin(X)" by (rule Fin_subset[OF b f])
qed

theorem cut_levels:
  assumes v: "v\<in>X -> K" and c: "small_cuts(X,v)"
  shows "levels_finite(X,digits,field_code,v)"
  unfolding levels_finite_def by (rule ballI, erule sumE, hypsubst, rule cut_bound(1)[OF v c], assumption,
    hypsubst, rule cut_bound(2)[OF v c], assumption)


end

end
