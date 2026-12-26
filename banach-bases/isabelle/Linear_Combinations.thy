theory Linear_Combinations
 imports Linear_Space
begin

context vector_ops
begin

lemma initial_sum: "lincomb(c,0)=org" unfolding combine_def by simp

lemma insert_term:
  assumes b: "B\<subseteq>V" and c: "c\<in>B -> K" and x: "x\<in>B"
    and s: "S\<in>Fin(B)" and n: "x\<notin>S"
  shows "lincomb(c,cons(x,S))=(if lincomb(c,S)\<in>V then (c`x*\<^sub>vx)+\<^sub>vlincomb(c,S) else lincomb(c,S))"
proof -
  let ?T="\<lambda>x y. if y\<in>V then (c`x*\<^sub>vx)+\<^sub>vy else y"
  note sub=FinD[OF Fin.consI[OF x s]]
  have comm: "\<And>u v y. \<lbrakk>u\<in>cons(x,S); v\<in>cons(x,S)\<rbrakk> \<Longrightarrow> ?T(u,?T(v,y))=?T(v,?T(u,y))"
  proof -
    fix u v y assume u: "u\<in>cons(x,S)" and v: "v\<in>cons(x,S)"
    note f=subsetD[OF sub u] and g=subsetD[OF sub v]
    note a=scale_closed[OF v_at[OF c f] subsetD[OF b f]] and d=scale_closed[OF v_at[OF c g] subsetD[OF b g]]
    show "?T(u,?T(v,y))=?T(v,?T(u,y))"
    proof (cases "y\<in>V")
      case True
      show ?thesis by (simp only: if_P[OF True] if_P[OF add_closed[OF a True]] if_P[OF add_closed[OF d True]]
          sum_lcomm[OF a d True])
    next
      case False
      show ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  show ?thesis unfolding combine_def by (rule tally_step[where T="?T", OF Fin_into_Finite[OF s] n comm])
qed

lemma lincomb_in:
  assumes b: "B\<subseteq>V" and c: "c\<in>B -> K" and s: "S\<in>Fin(B)"
  shows "lincomb(c,S)\<in>V" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by (simp add: initial_sum)
next
  case (cons x S)
  note x=cons.hyps(1) and t=cons.hyps(4)
  show ?case by (subst insert_term[OF b c cons.hyps(1-3)], subst if_P[OF t],
     rule add_closed[OF scale_closed[OF v_at[OF c x] subsetD[OF b x]] t])
qed

lemma lincomb_cons:
  assumes b: "B\<subseteq>V" and c: "c\<in>B -> K" and x: "x\<in>B" and s: "S\<in>Fin(B)" and n: "x\<notin>S"
  shows "lincomb(c,cons(x,S))=(c`x*\<^sub>vx)+\<^sub>vlincomb(c,S)"
  by (subst insert_term[OF b c x s n], subst if_P[OF lincomb_in[OF b c s]], rule refl)

lemma lincomb_trim:
  assumes b: "B\<subseteq>V" and c: "c\<in>B -> K" and s: "S\<in>Fin(B)"
  shows "lincomb(c,S)=lincomb(c,S\<inter>vsupp(B,c))" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by simp
next
  case (cons x S)
  note x=cons.hyps(1) and f=cons.hyps(2) and n=cons.hyps(3) and ih=cons.hyps(4)
  let ?U="vsupp(B,c)"
  show ?case
  proof (cases "c`x=z0")
    case True
    have q: "cons(x,S)\<inter>?U=S\<inter>?U" using True unfolding vsupp_def by blast
    show ?thesis by (subst q, subst lincomb_cons[OF b c x f n], subst True,
       subst act_zero[OF subsetD[OF b x]], subst origin_add[OF lincomb_in[OF b c f]], rule ih)
  next
    case False
    have q: "cons(x,S)\<inter>?U=cons(x,S\<inter>?U)" using x False unfolding vsupp_def by blast
    have off: "x\<notin>S\<inter>?U" using n by blast
    show ?thesis by (subst q, subst lincomb_cons[OF b c x f n],
        subst lincomb_cons[OF b c x Fin_IntI1[OF f] off], simp only: ih)
  qed
qed

lemma expand_in:
  "\<lbrakk>B\<subseteq>V; c\<in>smallv(B)\<rbrakk> \<Longrightarrow> expansion(B,c)\<in>V"
  by (rule lincomb_in[OF _ sv_fun sv_on], assumption+)
lemma expand_over:
  assumes b: "B\<subseteq>V" and c: "c\<in>B -> K" and s: "S\<in>Fin(B)" and h: "vsupp(B,c)\<subseteq>S"
  shows "expansion(B,c)=lincomb(c,S)"
proof -
  have t: "S\<inter>vsupp(B,c)=vsupp(B,c)" using h by blast
  show ?thesis by (rule sym, subst lincomb_trim[OF b c s], simp only: t)
qed



lemma lincomb_plus:
  assumes b: "B\<subseteq>V" and c: "c\<in>B -> K" and d: "d\<in>B -> K" and s: "S\<in>Fin(B)"
  shows "lincomb(vplus(B,c,d),S)=lincomb(c,S)+\<^sub>vlincomb(d,S)" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by (simp add: initial_sum)
next
  case (cons x S)
  note x=cons.hyps(1) and f=cons.hyps(2) and t=subsetD[OF b x]
  note a=v_at[OF c x] and e=v_at[OF d x]
  show ?case by (simp only: lincomb_cons[OF b vp_ok[OF c d] cons.hyps(1-3)] lincomb_cons[OF b c cons.hyps(1-3)]
      lincomb_cons[OF b d cons.hyps(1-3)] vp_at[OF x] plus_act[OF a e t] cons.hyps(4),
      rule sums_cross[OF scale_closed[OF a t] scale_closed[OF e t] lincomb_in[OF b c f] lincomb_in[OF b d f]])
qed

lemma lincomb_scale:
  assumes b: "B\<subseteq>V" and a: "a\<in>K" and c: "c\<in>B -> K" and s: "S\<in>Fin(B)"
  shows "lincomb(vscale(B,a,c),S)=a*\<^sub>vlincomb(c,S)" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by (simp add: initial_sum a)
next
  case (cons x S)
  note x=cons.hyps(1) and f=cons.hyps(2) and t=subsetD[OF b x] and e=v_at[OF c x]
  show ?case by (simp only: lincomb_cons[OF b vm_ok[OF a c] cons.hyps(1-3)] lincomb_cons[OF b c cons.hyps(1-3)]
      vm_at[OF x] act_assoc[OF a e t] cons.hyps(4) act_plus[OF a scale_closed[OF e t] lincomb_in[OF b c f]])
qed

lemma expand_zero: "expansion(B,nullv(B))=org" by (simp only: vs_null initial_sum)
lemma expand_unit:
  assumes b: "B\<subseteq>V" and x: "x\<in>B"
  shows "expansion(B,unitv(B,x))=x"
  by (subst vs_unit[OF x], subst lincomb_cons[OF b unit_ok x Fin.emptyI], simp,
      simp add: x initial_sum subsetD[OF b x])

lemma expand_plus:
  assumes b: "B\<subseteq>V" and c: "c\<in>smallv(B)" and d: "d\<in>smallv(B)"
  shows "expansion(B,vplus(B,c,d))=expansion(B,c)+\<^sub>vexpansion(B,d)"
proof -
  note s=Fin_UnI[OF sv_on[OF c] sv_on[OF d]] and x=sv_fun[OF c] and y=sv_fun[OF d]
  show ?thesis by (subst expand_over[OF b vp_ok[OF x y] s vs_plus_sub],
      subst expand_over[OF b x s Un_upper1], subst expand_over[OF b y s Un_upper2],
      rule lincomb_plus[OF b x y s])
qed

lemma expand_scale:
  assumes b: "B\<subseteq>V" and a: "a\<in>K" and c: "c\<in>smallv(B)"
  shows "expansion(B,vscale(B,a,c))=a*\<^sub>vexpansion(B,c)"
  by (subst expand_over[OF b vm_ok[OF a sv_fun[OF c]] sv_on[OF c] vs_scale_sub[OF a]],
      rule lincomb_scale[OF b a sv_fun[OF c] sv_on[OF c]])

lemma negative_word:
  assumes c: "c\<in>B -> K" and d: "d\<in>B -> K"
  shows "vdiff(B,c,d)=vplus(B,c,vscale(B,negK(u1),d))"
  by (rule fun_extension[OF vd_ok[OF c d] vp_ok[OF c vm_ok[OF kneg[OF k1] d]]],
      simp add: subK_def km_neg_left v_at[OF d])

lemma expand_diff:
  assumes b: "B\<subseteq>V" and c: "c\<in>smallv(B)" and d: "d\<in>smallv(B)"
  shows "expansion(B,vdiff(B,c,d))=expansion(B,c)-\<^sub>vexpansion(B,d)"
  by (simp only: negative_word[OF sv_fun[OF c] sv_fun[OF d]] expand_plus[OF b c sv_m[OF kneg[OF k1] d]]
      expand_scale[OF b kneg[OF k1] d] vsubtraction_def)

end

end
