theory Block_Points
 imports Balanced_Kernel
begin

context block_space
begin

section \<open>Point differences are present and isolated units are absent\<close>

abbreviation spike where "spike(x) \<equiv> unitv(X,x)"
abbreviation dipole where "dipole(x,y) \<equiv> vdiff(X,spike(x),spike(y))"
lemmas bp=subsetD[OF block_sub]

lemma ker_dipole:
  assumes c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C"
  shows "dipole(x,y)\<in>kernel"
proof (rule kerI[OF sums.cap_diff[OF unit_capped[OF bp[OF c x]] unit_capped[OF bp[OF c y]]]])
  fix D d assume D: "D\<in>L" and d: "z0<\<^sub>kd"
  let ?F="{x,y}\<inter>D"
  have t: "?F\<in>Fin(D)" by (rule Finite_Fin, rule subset_Finite[OF Int_lower1], simp, blast)
  show "beyond(D,\<lambda>G. mag(fsum(dipole(x,y),G))\<le>\<^sub>kd)"
  proof (rule beyond_intro[OF t])
    fix G assume g: "G\<in>Fin(D)" and h: "?F\<subseteq>G"
    note u=block_finite[OF D g]
    have cd: "x\<in>D \<longleftrightarrow> y\<in>D" using blocks c D x y unfolding separate_blocks_def by (blast 9)
    have k: "x\<in>G \<longleftrightarrow> y\<in>G" using h FinD[OF g] cd by blast
    have a: "fsum(spike(x),G)=fsum(spike(y),G)"
      by (subst fsum_unit[OF bp[OF c x] u], subst fsum_unit[OF bp[OF c y] u], simp only: k)
    show "mag(fsum(dipole(x,y),G))\<le>\<^sub>kd" by (subst fsum_diff[OF unit_ok unit_ok u], subst a,
        subst ks_self[OF fsum_in[OF unit_ok u]], subst mag_0, rule kt_le[OF d])
  qed
qed

lemma sum_local:
  assumes c: "C\<in>L" and f: "F\<in>Fin(C)" and v: "v\<in>X -> K" and w: "w\<in>X -> K"
    and eq: "\<And>i. i\<in>C \<Longrightarrow> v`i=w`i"
  shows "fsum(v,F)=fsum(w,F)" using f
proof (induct F rule: Fin_induct)
  case 0
  show ?case by simp
next
  case (cons i S)
  note i=bp[OF c cons.hyps(1)] and u=block_finite[OF c cons.hyps(2)] and n=cons.hyps(3)
  show ?case by (simp only: fsum_cons[OF v i u n] fsum_cons[OF w i u n]
       eq[OF cons.hyps(1)] cons.hyps(4))
qed

lemma ker_no_spike:
  assumes c: "C\<in>L" and x: "x\<in>C" and v: "v\<in>kernel"
  shows "\<exists>i\<in>C. vdiff(X,spike(x),v)`i\<noteq>z0"
proof (rule ccontr)
  assume n: "\<not>(\<exists>i\<in>C. vdiff(X,spike(x),v)`i\<noteq>z0)"
  have eq: "\<And>i. i\<in>C \<Longrightarrow> v`i=spike(x)`i"
  proof -
    fix i assume i: "i\<in>C"
    note j=bp[OF c i]
    have e: "vdiff(X,spike(x),v)`i=z0" using i n by blast
    show "v`i=spike(x)`i" by (rule sym,
      rule iffD1[OF ks_eq[OF v_at[OF unit_ok j] v_at[OF ker_fun[OF v] j]]],
      subst vd_at[OF j,symmetric], rule e)
  qed
  obtain a where a: "z0<\<^sub>ka" and u: "a+\<^sub>ka=u1" using halve[OF kt_one] by blast
  obtain G where g: "G\<in>Fin(C)" and sub: "{x}\<subseteq>G" and h: "mag(fsum(v,G))\<le>\<^sub>ka"
    by (rule beyond_some[OF kerD[OF v c a] Fin.consI[OF x Fin.emptyI]], rule that, assumption+)
  have k: "x\<in>G" using sub by blast
  have l: "u1\<le>\<^sub>ka" using h by (simp only: sum_local[OF c g ker_fun[OF v] unit_ok eq]
       fsum_unit[OF bp[OF c x] block_finite[OF c g]] if_P[OF k] mag_1)
  have p: "a<\<^sub>ku1" by (subst u[symmetric], rule kt_double[OF a])
  show False by (rule notE[OF kt_noteq[OF p] l])
qed

theorem kernel_balances: "balances(X,L,kernel)"
  by (unfold balances_def, intro ballI conjI, rule ker_dipole, assumption+, rule ker_no_spike, assumption+)


end

end
