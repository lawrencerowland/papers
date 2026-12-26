theory Sum_Probes
 imports Field_Sums Probe_Completion Signed_Levels
begin

context real_field
begin

lemma tends_sum:
  assumes s: "s\<in>nat -> (I -> K)" and v: "v\<in>I -> K" and t: "S\<in>Fin(I)"
    and h: "\<And>i. i\<in>I \<Longrightarrow> tendsK(\<lambda>n. s`n`i,v`i)"
  shows "tendsK(\<lambda>n. fsum(s`n,S),fsum(v,S))" using t
proof (induct S rule: Fin_induct)
  case 0
  show ?case by (simp only: fsum_empty, rule tends_const[OF k0])
next
  case (cons i S)
  note a=tends_add[OF h[OF cons.hyps(1)] cons.hyps(4)]
  show ?case by (rule tends_cong[OF a],
       rule fsum_cons[OF apply_type[OF s] cons.hyps(1-3)], assumption, rule fsum_cons[OF v cons.hyps(1-3)])
qed

end

section \<open>Use every signed finite partial sum as a reading\<close>

locale sum_space = real_field +
  fixes X :: i
begin

sublocale sums: probes K z0 u1 plusK multK negK leK X "Fin(X)" fsum
proof (unfold_locales)
  show "\<And>v t. \<lbrakk>v\<in>X -> K; t\<in>Fin(X)\<rbrakk> \<Longrightarrow> fsum(v,t)\<in>K" by (rule fsum_in, assumption+)
  show "\<And>t. t\<in>Fin(X) \<Longrightarrow> fsum(nullv(X),t)=z0" by (rule fsum_zero, assumption)
  show "\<And>x y t. \<lbrakk>x\<in>X -> K; y\<in>X -> K; t\<in>Fin(X)\<rbrakk> \<Longrightarrow> fsum(vplus(X,x,y),t)=fsum(x,t)+\<^sub>kfsum(y,t)"
    by (rule fsum_plus, assumption+)
  show "\<And>x y t. \<lbrakk>x\<in>X -> K; y\<in>X -> K; t\<in>Fin(X)\<rbrakk> \<Longrightarrow> fsum(vdiff(X,x,y),t)=fsum(x,t)-\<^sub>kfsum(y,t)"
    by (rule fsum_diff, assumption+)
  show "\<And>a x t. \<lbrakk>a\<in>K; x\<in>X -> K; t\<in>Fin(X)\<rbrakk> \<Longrightarrow> fsum(vscale(X,a,x),t)=a*\<^sub>kfsum(x,t)"
    by (rule fsum_scale, assumption+)
  show "\<And>i. i\<in>X \<Longrightarrow> \<exists>t\<in>Fin(X). \<forall>v\<in>X -> K. fsum(v,t)=v`i"
    by (rule bexI, rule ballI, rule fsum_single, assumption+, rule Fin.consI, assumption, rule Fin.emptyI)
  show "\<And>s v t. \<lbrakk>s\<in>nat -> (X -> K); v\<in>X -> K; t\<in>Fin(X); \<And>i. i\<in>X \<Longrightarrow> tendsK(\<lambda>n. s`n`i,v`i)\<rbrakk>
        \<Longrightarrow> tendsK(\<lambda>n. fsum(s`n,t),fsum(v,t))" by (rule tends_sum, assumption+)
qed

lemma unit_capped:
  assumes x: "x\<in>X"
  shows "unitv(X,x)\<in>sums.capped"
  by (rule sums.capI[OF unit_ok kr_one], subst fsum_unit[OF x], assumption, auto)

lemma nearly_top:
  assumes v: "v\<in>sums.capped" and d: "z0<\<^sub>kd"
  shows "\<exists>F\<in>Fin(X). \<forall>i\<in>X. i\<notin>F \<longrightarrow> v`i\<le>\<^sub>kd"
proof -
  let ?S="{fsum(v,F). F\<in>Fin(X)}"
  note f=sums.capF[OF v] and k=ktr[OF d]
  have b: "upperK(?S,sums.bound(v))"
    by (rule upper_intro[OF sums.bound_in[OF v]], erule RepFunE, hypsubst, rule kr_trans,
        rule mag_self[OF fsum_in[OF f]], assumption, rule sums.bound_probe[OF v], assumption)
  have t: "fsum(v,0)\<in>?S" by (rule RepFunI[OF Fin.emptyI])
  note a=bounded_intro[OF t b] and m=sup_in[OF a]
  have h: "supK(?S)-\<^sub>kd<\<^sub>ksupK(?S)"
    by (rule kt_cancel_add[OF ksub[OF m k] m k], subst ka_restore[OF m k], rule kt_add_pos[OF m d])
  obtain F where F: "F\<in>Fin(X)" and p: "supK(?S)-\<^sub>kd<\<^sub>kfsum(v,F)" using sup_exceeds[OF a h] by blast
  have l: "supK(?S)\<le>\<^sub>kd+\<^sub>kfsum(v,F)"
    by (subst ka_sym[OF k fsum_in[OF f F]], rule kr_minus_left[OF m k kt_le[OF p]])
  show ?thesis
  proof (rule bexI[where x=F], intro ballI impI)
    fix i assume i: "i\<in>X" and n: "i\<notin>F"
    have u: "fsum(v,cons(i,F))\<in>?S" by (rule RepFunI[OF Fin.consI[OF i F]])
    show "v`i\<le>\<^sub>kd" by (rule kr_cancel_add[OF v_at[OF f i] k fsum_in[OF f F]],
       subst fsum_cons[OF f i F n,symmetric], rule kr_trans[OF sup_bounds[OF a u] l])
  next
    show "F\<in>Fin(X)" by (rule F)
  qed
qed


theorem sum_levels:
  assumes v: "v\<in>sums.capped"
  shows "small_cuts(X,v)"
proof (unfold small_cuts_def, intro ballI impI)
  fix d assume k: "d\<in>K" and d: "z0<\<^sub>kd"
  let ?w="vdiff(X,nullv(X),v)"
  note w=sums.cap_diff[OF sums.cap_zero v]
  obtain F where F: "F\<in>Fin(X)" and a: "\<forall>i\<in>X. i\<notin>F \<longrightarrow> v`i\<le>\<^sub>kd" using nearly_top[OF v d] by blast
  obtain G where G: "G\<in>Fin(X)" and b: "\<forall>i\<in>X. i\<notin>G \<longrightarrow> ?w`i\<le>\<^sub>kd" using nearly_top[OF w d] by blast
  have sub: "{i\<in>X. d<\<^sub>kmag(v`i)}\<subseteq>F\<union>G"
  proof (rule subsetI, erule CollectE, rule ccontr)
    fix i assume i: "i\<in>X" and t: "d<\<^sub>kmag(v`i)" and n: "i\<notin>F\<union>G"
    have l: "v`i\<le>\<^sub>kd" using i a n by blast
    have r: "?w`i\<le>\<^sub>kd" using i b n by blast
    have h: "negK(v`i)\<le>\<^sub>kd" using r by (simp only: vd_at[OF i] null_at[OF i] k0s[OF v_at[OF sums.capF[OF v] i]])
    show False by (rule notE[OF kt_noteq[OF t] mag_le[OF l h]])
  qed
  show "Finite({i\<in>X. d<\<^sub>kmag(v`i)})" by (rule subset_Finite[OF sub Fin_into_Finite[OF Fin_UnI[OF F G]]])
qed

lemma sum_classified:
  assumes v: "V\<subseteq>sums.capped"
  shows "\<And>x. x\<in>V \<Longrightarrow> levels_finite(X,digits,field_code,x) \<and>
                        (\<forall>i\<in>X. levels_finite(X,digits,field_code,vdiff(X,unitv(X,i),x)))"
proof -
  fix x assume x: "x\<in>V"
  note h=subsetD[OF v x]
  have k: "\<And>i. i\<in>X \<Longrightarrow> vdiff(X,unitv(X,i),x)\<in>sums.capped" by (rule sums.cap_diff[OF unit_capped h], assumption)
  show "levels_finite(X,digits,field_code,x) \<and> (\<forall>i\<in>X. levels_finite(X,digits,field_code,vdiff(X,unitv(X,i),x)))"
    by (rule conjI[OF cut_levels[OF sums.capF[OF h] sum_levels[OF h]]], rule ballI,
      rule cut_levels[OF sums.capF[OF k] sum_levels[OF k]], assumption+)
qed

end

end
