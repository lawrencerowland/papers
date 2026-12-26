theory Field_Sums
 imports Point_Space
begin

context word_field
begin

section \<open>Sums over an unordered finite set\<close>

definition push_sum :: "[i,i,i]\<Rightarrow>i" where
  "push_sum(v,i,a) \<equiv> (if a\<in>K then v`i+\<^sub>ka else a)"
definition fsum :: "[i,i]\<Rightarrow>i" where
  "fsum(v,S) \<equiv> tally(S,z0,\<lambda>i a. push_sum(v,i,a))"

lemma fsum_empty [simp]: "fsum(v,0)=z0" unfolding fsum_def by simp

lemma push_commute:
  assumes v: "v\<in>I -> K" and i: "i\<in>I" and j: "j\<in>I"
  shows "push_sum(v,i,push_sum(v,j,a))=push_sum(v,j,push_sum(v,i,a))"
  unfolding push_sum_def by (cases "a\<in>K", simp add: v_at[OF v i] v_at[OF v j] ka_lcomm, simp)

lemma fsum_push:
  assumes v: "v\<in>I -> K" and i: "i\<in>I" and s: "S\<in>Fin(I)" and n: "i\<notin>S"
  shows "fsum(v,cons(i,S))=push_sum(v,i,fsum(v,S))"
proof -
  have sub: "cons(i,S)\<subseteq>I" by (rule FinD[OF Fin.consI[OF i s]])
  show ?thesis unfolding fsum_def by (rule tally_step[OF Fin_into_Finite[OF s] n],
       rule push_commute[OF v subsetD[OF sub] subsetD[OF sub]], assumption+)
qed

lemma fsum_in:
  assumes v: "v\<in>I -> K" and s: "S\<in>Fin(I)"
  shows "fsum(v,S)\<in>K" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by simp
next
  case (cons i S)
  show ?case by (subst fsum_push[OF v cons.hyps(1-3)], simp add: push_sum_def cons.hyps(4) v_at[OF v cons.hyps(1)])
qed

lemma fsum_cons:
  assumes v: "v\<in>I -> K" and i: "i\<in>I" and s: "S\<in>Fin(I)" and n: "i\<notin>S"
  shows "fsum(v,cons(i,S))=v`i+\<^sub>kfsum(v,S)"
  by (subst fsum_push[OF v i s n], unfold push_sum_def, subst if_P[OF fsum_in[OF v s]], rule refl)

lemma fsum_single:
  assumes v: "v\<in>I -> K" and i: "i\<in>I"
  shows "fsum(v,{i})=v`i"
  by (subst fsum_cons[OF v i Fin.emptyI], simp, simp add: v_at[OF v i])

lemma fsum_unit:
  assumes x: "x\<in>I" and s: "S\<in>Fin(I)"
  shows "fsum(unitv(I,x),S)=(if x\<in>S then u1 else z0)" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by simp
next
  case (cons i S)
  show ?case by (subst fsum_cons[OF unit_ok cons.hyps(1-3)], subst cons.hyps(4),
      subst unit_at[OF cons.hyps(1)], cases "x=i", simp add: cons.hyps(3), auto)
qed

lemma fsum_zero:
  assumes s: "S\<in>Fin(I)"
  shows "fsum(nullv(I),S)=z0" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by simp
next
  case (cons i S)
  show ?case by (subst fsum_cons[OF null_ok cons.hyps(1-3)], simp add: cons.hyps(1,4))
qed



lemma fsum_plus:
  assumes x: "x\<in>I -> K" and y: "y\<in>I -> K" and s: "S\<in>Fin(I)"
  shows "fsum(vplus(I,x,y),S)=fsum(x,S)+\<^sub>kfsum(y,S)" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by simp
next
  case (cons i S)
  note i=cons.hyps(1) and f=cons.hyps(2)
  show ?case by (simp only: fsum_cons[OF vp_ok[OF x y] cons.hyps(1-3)] fsum_cons[OF x cons.hyps(1-3)]
        fsum_cons[OF y cons.hyps(1-3)] vp_at[OF i] cons.hyps(4),
      rule sym, rule ka_rearrange[OF v_at[OF x i] fsum_in[OF x f] v_at[OF y i] fsum_in[OF y f]])
qed

lemma fsum_diff:
  assumes x: "x\<in>I -> K" and y: "y\<in>I -> K" and s: "S\<in>Fin(I)"
  shows "fsum(vdiff(I,x,y),S)=fsum(x,S)-\<^sub>kfsum(y,S)" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by simp
next
  case (cons i S)
  note i=cons.hyps(1) and f=cons.hyps(2)
  show ?case by (simp only: fsum_cons[OF vd_ok[OF x y] cons.hyps(1-3)] fsum_cons[OF x cons.hyps(1-3)]
        fsum_cons[OF y cons.hyps(1-3)] vd_at[OF i] cons.hyps(4),
      rule sym, rule ks_add[OF v_at[OF x i] fsum_in[OF x f] v_at[OF y i] fsum_in[OF y f]])
qed

lemma fsum_scale:
  assumes a: "a\<in>K" and x: "x\<in>I -> K" and s: "S\<in>Fin(I)"
  shows "fsum(vscale(I,a,x),S)=a*\<^sub>kfsum(x,S)" using s
proof (induct S rule: Fin_induct)
  case 0
  show ?case by (simp add: a)
next
  case (cons i S)
  note i=cons.hyps(1) and f=cons.hyps(2)
  show ?case by (simp only: fsum_cons[OF vm_ok[OF a x] cons.hyps(1-3)] fsum_cons[OF x cons.hyps(1-3)]
      vm_at[OF i] cons.hyps(4) km_dist[OF a v_at[OF x i] fsum_in[OF x f]])
qed

end

end
