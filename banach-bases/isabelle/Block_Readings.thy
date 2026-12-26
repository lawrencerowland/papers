theory Block_Readings
 imports Finite_Levels Coordinate_Parts Row_Transfer
begin

section \<open>Spaces with point differences but no isolated unit on a block\<close>

context word_field
begin

definition balances :: "[i,i,i]\<Rightarrow>o" where
  "balances(X,L,V) \<equiv> (\<forall>C\<in>L. \<forall>x\<in>C.
    (\<forall>y\<in>C. vdiff(X,unitv(X,x),unitv(X,y))\<in>V) \<and>
    (\<forall>v\<in>V. \<exists>i\<in>C. vdiff(X,unitv(X,x),v)`i\<noteq>z0))"

definition classified :: "[i,i,i,i]\<Rightarrow>o" where
  "classified(X,T,e,V) \<equiv> wo_set(T) \<and> e\<in>inj(K,Pow(T)) \<and> e`z0=0 \<and>
    (\<forall>v\<in>V. levels_finite(X,T,e,v) \<and> (\<forall>x\<in>X. levels_finite(X,T,e,vdiff(X,unitv(X,x),v))))"

definition balance_spaces :: o where
  "balance_spaces \<equiv> (\<forall>A L. wo_set(A) \<longrightarrow> separate_blocks(Pow(A),L) \<longrightarrow>
     (\<exists>V T e. free_on(Pow(A),V) \<and> balances(Pow(A),L,V) \<and> classified(Pow(A),T,e,V)))"

lemma classified_selector:
  assumes p: "power_selection" and w: "wo_set(A)" and c: "coordinates(Pow(A),V,B,j)"
    and d: "classified(Pow(A),T,e,V)"
  shows "\<exists>s. word_selector(B,K,s)"
proof -
  have t: "wo_set(T)" and e: "e\<in>inj(K,Pow(T))" and f: "\<And>v. v\<in>V \<Longrightarrow> levels_finite(Pow(A),T,e,v)"
    using d unfolding classified_def by blast+
  have b: "B \<lesssim> V" using cc_unit_inj[OF c] unfolding lepoll_def by blast
  have h: "V \<lesssim> Pow(T\<times>tests(A))" by (rule levels_small[OF e sb_sub[OF cc_sb[OF c]] f])
  show ?thesis by (rule power_get[OF p wo_pair[OF t wo_tests[OF w]] lepoll_trans[OF b h] k0])
qed

end

locale block_readings = word_field +
  fixes A L V B j T e r q s :: i
  assumes sep: "separate_blocks(Pow(A),L)"
    and basis: "coordinates(Pow(A),V,B,j)"
    and balanced: "balances(Pow(A),L,V)"
    and classed: "classified(Pow(A),T,e,V)"
    and order_r: "well_ord(T,r)"
    and order_q: "well_ord(tests(A),q)"
    and selected: "word_selector(B,K,s)"
begin

abbreviation points where "points \<equiv> Pow(A)"
abbreviation one_at where "one_at(x) \<equiv> unitv(points,x)"
abbreviation vec where "vec(b) \<equiv> converse(j)`unitv(B,b)"
abbreviation pin where "pin(C,v) \<equiv> level_pick(A,T,e,r,q,C,v)"
abbreviation delta where "delta(x,y) \<equiv> vdiff(points,one_at(x),one_at(y))"

lemmas bspace=cc_sb[OF basis]
lemmas bt=sb_fun[OF bspace]
lemma block_subset: "C\<in>L \<Longrightarrow> C\<subseteq>points" using sep unfolding separate_blocks_def by blast
lemma block_inhabited: "C\<in>L \<Longrightarrow> C\<noteq>0" using sep unfolding separate_blocks_def by blast
lemmas point_of=subsetD[OF block_subset]
lemma delta_in: "\<lbrakk>C\<in>L; x\<in>C; y\<in>C\<rbrakk> \<Longrightarrow> delta(x,y)\<in>V" using balanced unfolding balances_def by blast
lemma residual: "\<lbrakk>C\<in>L; x\<in>C; v\<in>V\<rbrakk> \<Longrightarrow> \<exists>i\<in>C. vdiff(points,one_at(x),v)`i\<noteq>z0"
  using balanced unfolding balances_def by blast
lemma e_inj: "e\<in>inj(K,Pow(T))" using classed unfolding classified_def by blast
lemma e0: "e`z0=0" using classed unfolding classified_def by blast
lemma lv: "v\<in>V \<Longrightarrow> levels_finite(points,T,e,v)" using classed unfolding classified_def by blast
lemma lr: "\<lbrakk>v\<in>V; x\<in>points\<rbrakk> \<Longrightarrow> levels_finite(points,T,e,vdiff(points,one_at(x),v))"
  using classed unfolding classified_def by blast

definition active :: "i\<Rightarrow>i" where
  "active(C) \<equiv> {b\<in>B. \<exists>i\<in>C. vec(b)`i\<noteq>z0}"

lemma active_in: "b\<in>active(C) \<Longrightarrow> b\<in>B" unfolding active_def by blast
lemma inactive: "\<lbrakk>b\<in>B; b\<notin>active(C); i\<in>C\<rbrakk> \<Longrightarrow> vec(b)`i=z0" unfolding active_def by blast

lemma pin_vec:
  assumes c: "C\<in>L" and a: "b\<in>active(C)"
  shows "pin(C,vec(b))\<in>C"
  by (rule level_pick_in[OF order_r order_q e_inj k0 e0 block_subset[OF c]
        bt[OF cc_one[OF basis active_in[OF a]]] lv[OF cc_one[OF basis active_in[OF a]]]],
      use a in \<open>unfold active_def, blast\<close>)

lemma pin_residual:
  assumes c: "C\<in>L" and x: "x\<in>C" and v: "v\<in>V"
  shows "pin(C,vdiff(points,one_at(x),v))\<in>C"
  by (rule level_pick_in[OF order_r order_q e_inj k0 e0 block_subset[OF c]
        vd_ok[OF unit_ok bt[OF v]] lr[OF v point_of[OF c x]] residual[OF c x v]])

definition anchored :: "[i,i]\<Rightarrow>i" where
  "anchored(C,x) \<equiv> (\<lambda>b\<in>B. if b\<in>active(C) then j`delta(x,pin(C,vec(b)))`b else z0)"

lemma anchored_yes: "b\<in>active(C) \<Longrightarrow> anchored(C,x)`b=j`delta(x,pin(C,vec(b)))`b"
  unfolding anchored_def by (simp add: active_in)
lemma anchored_no: "\<lbrakk>b\<in>B; b\<notin>active(C)\<rbrakk> \<Longrightarrow> anchored(C,x)`b=z0"
  unfolding anchored_def by simp

lemma anchored_type:
  assumes c: "C\<in>L" and x: "x\<in>C"
  shows "anchored(C,x)\<in>B -> K"
proof (unfold anchored_def, rule lam_type)
  fix b assume b: "b\<in>B"
  show "(if b\<in>active(C) then j`delta(x,pin(C,vec(b)))`b else z0)\<in>K"
    by (cases "b\<in>active(C)", subst if_P, assumption, rule v_at[OF sv_fun[OF cc_val[OF basis delta_in[OF c x pin_vec[OF c]]]] b],
        assumption, simp)
qed


lemma anchored_diff:
  assumes c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C"
  shows "vdiff(B,anchored(C,x),anchored(C,y))=vpart(B,active(C),j`delta(x,y))"
proof (rule fun_extension[OF vd_ok[OF anchored_type[OF c x] anchored_type[OF c y]]
           part_fun[OF sv_fun[OF cc_val[OF basis delta_in[OF c x y]]]]])
  fix b assume b: "b\<in>B"
  show "vdiff(B,anchored(C,x),anchored(C,y))`b=vpart(B,active(C),j`delta(x,y))`b"
  proof (cases "b\<in>active(C)")
    case True
    note a=pin_vec[OF c True]
    have h: "j`delta(x,y)=vdiff(B,j`delta(x,pin(C,vec(b))),j`delta(y,pin(C,vec(b))))"
      by (subst vl_d[OF cc_lin[OF basis] delta_in[OF c x a] delta_in[OF c y a],symmetric],
          subst vd_sub[OF unit_ok unit_ok unit_ok], rule refl)
    show ?thesis by (simp only: vd_at[OF b] anchored_yes[OF True] part_in[OF b True] h)
  next
    case False
    show ?thesis by (simp only: vd_at[OF b] anchored_no[OF b False] part_out[OF b False] ks_self[OF k0])
  qed
qed

lemma anchored_finite:
  assumes c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C"
  shows "Finite(mismatch(B,anchored(C,x),anchored(C,y)))"
  by (unfold mismatch_def, subst vs_diff[OF anchored_type[OF c x] anchored_type[OF c y],symmetric],
      subst anchored_diff[OF c x y], rule sv_fin[OF part_sv[OF cc_val[OF basis delta_in[OF c x y]]]])

lemma selected_anchor:
  assumes c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C"
  shows "s`anchored(C,x)=s`anchored(C,y)"
  by (rule selector_agree[OF selected anchored_type[OF c x] anchored_type[OF c y] anchored_finite[OF c x y]])

definition finite_tail :: "[i,i]\<Rightarrow>i" where
  "finite_tail(C,x) \<equiv> vdiff(B,anchored(C,x),s`anchored(C,x))"

lemma tail_small:
  assumes c: "C\<in>L" and x: "x\<in>C"
  shows "finite_tail(C,x)\<in>smallv(B)"
proof -
  note f=anchored_type[OF c x] and h=selector_close[OF selected f] and t=chart_word[OF h]
  have z: "Finite(mismatch(B,anchored(C,x),s`anchored(C,x)))" using h unfolding chart_def by blast
  show ?thesis by (unfold finite_tail_def smallv_def, rule CollectI, rule vd_ok[OF f t],
        subst vs_diff[OF f t], rule z[unfolded mismatch_def])
qed

lemma tail_subtract:
  assumes c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C"
  shows "vdiff(B,finite_tail(C,x),finite_tail(C,y))=vpart(B,active(C),j`delta(x,y))"
  unfolding finite_tail_def by (subst selected_anchor[OF c x y],
    subst vd_sub[OF anchored_type[OF c x] anchored_type[OF c y] chart_word[OF selector_close[OF selected anchored_type[OF c y]]]],
    rule anchored_diff[OF c x y])

definition synthesis :: "[i,i]\<Rightarrow>i" where
  "synthesis(C,x) \<equiv> converse(j)`finite_tail(C,x)"

lemma syn_in: "\<lbrakk>C\<in>L; x\<in>C\<rbrakk> \<Longrightarrow> synthesis(C,x)\<in>V"
  unfolding synthesis_def by (rule cc_syn[OF basis tail_small], assumption+)

lemma synth_diff:
  assumes c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C"
  shows "vdiff(points,synthesis(C,x),synthesis(C,y))=vproject(B,j,active(C),delta(x,y))"
  unfolding synthesis_def vproject_def by (subst cc_back_d[OF basis tail_small[OF c x] tail_small[OF c y],symmetric],
     subst tail_subtract[OF c x y], rule refl)


lemma local_projection:
  assumes c: "C\<in>L" and i: "i\<in>C" and v: "v\<in>V"
  shows "vproject(B,j,active(C),v)`i=v`i"
proof -
  let ?w="vproject(B,j,active(C),v)"
  let ?d="vdiff(points,v,?w)"
  note a=point_of[OF c i] and p=vproject_in[OF basis v] and d=sb_d[OF bspace v p]
  have off: "\<And>b. b\<in>vsupp(B,j`?d) \<Longrightarrow> vec(b)`i=z0"
  proof -
    fix b assume b: "b\<in>vsupp(B,j`?d)"
    have h: "b\<in>B" by (rule subsetD[OF vs_in b])
    have n: "b\<notin>active(C)" using b by (subst (asm) vproject_remainder[OF basis v], blast)
    show "vec(b)`i=z0" by (rule inactive[OF h n i])
  qed
  have z: "?d`i=z0" using cc_zero_at[OF basis a cc_val[OF basis d] off] by (simp only: cc_rec[OF basis d])
  show ?thesis by (rule sym, rule iffD1[OF ks_eq[OF v_at[OF bt[OF v] a] v_at[OF bt[OF p] a]]],
      use z in \<open>simp only: vd_at[OF a]\<close>)
qed

definition witness :: "[i,i]\<Rightarrow>i" where
  "witness(C,x) \<equiv> vdiff(points,one_at(x),synthesis(C,x))"

lemma witness_independent:
  assumes c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C" and i: "i\<in>C"
  shows "witness(C,x)`i=witness(C,y)`i"
proof -
  note a=point_of[OF c i]
  have h: "vdiff(points,synthesis(C,x),synthesis(C,y))`i=delta(x,y)`i"
    by (subst synth_diff[OF c x y], rule local_projection[OF c i delta_in[OF c x y]])
  show ?thesis unfolding witness_def by (simp only: vd_at[OF a],
    rule ks_move[OF v_at[OF unit_ok a] v_at[OF unit_ok a] v_at[OF bt[OF syn_in[OF c x]] a] v_at[OF bt[OF syn_in[OF c y]] a]],
    rule sym, use h in \<open>simp only: vd_at[OF a]\<close>)
qed

lemma common_choice:
  assumes c: "C\<in>L"
  shows "\<exists>!t. t\<in>C \<and> (\<forall>x\<in>C. t=pin(C,witness(C,x)))"
proof -
  obtain x where x: "x\<in>C" using block_inhabited[OF c] by blast
  have p: "pin(C,witness(C,x))\<in>C" unfolding witness_def by (rule pin_residual[OF c x syn_in[OF c x]])
  have e: "\<forall>y\<in>C. pin(C,witness(C,x))=pin(C,witness(C,y))"
    by (rule ballI, rule level_pick_local, rule witness_independent[OF c x], assumption+)
  show ?thesis by (rule ex1I[where a="pin(C,witness(C,x))"], rule conjI[OF p e], erule conjE, erule bspec, rule x)
qed

theorem simultaneous_pins: "\<exists>f. f\<in>(\<Prod>C\<in>L. C)"
  by (rule exI[where x="\<lambda>C\<in>L. THE t. t\<in>C \<and> (\<forall>x\<in>C. t=pin(C,witness(C,x)))"],
      rule lam_type, rule conjunct1, rule theI, rule common_choice, assumption)

end

end
