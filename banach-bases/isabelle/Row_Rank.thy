theory Row_Rank
 imports Point_Space
begin

context word_field
begin

section \<open>Counting the changed rows by deleting one coordinate at a time\<close>

definition local_reader :: "[i,[i,i]\<Rightarrow>i]\<Rightarrow>o" where
  "local_reader(B,h) \<equiv> (\<forall>x. h(x,nullv(B))=z0 \<and>
     (\<forall>v\<in>smallv(B). \<forall>w\<in>smallv(B). \<forall>a\<in>K.
       h(x,vdiff(B,v,vscale(B,a,w)))=h(x,v)-\<^sub>ka*\<^sub>kh(x,w)))"

definition singles :: "[i,i,i,[i,i]\<Rightarrow>i]\<Rightarrow>o" where
  "singles(B,S,X,h) \<equiv> (\<forall>x\<in>X. \<exists>v\<in>smallv(B). vsupp(B,v)\<subseteq>S \<and>
                       (\<forall>y\<in>X. h(y,v)=(if y=x then u1 else z0)))"

lemma reader_pivot:
  assumes r: "local_reader(B,h)" and s: "singles(B,cons(b,S),X,h)" and b: "b\<in>B"
    and x: "x\<in>X" and v: "v\<in>smallv(B)" and live: "v`b\<noteq>z0" and l: "vsupp(B,v)\<subseteq>cons(b,S)"
    and id: "\<forall>y\<in>X. h(y,v)=(if y=x then u1 else z0)"
  shows "singles(B,S,X-{x},h)"
proof (unfold singles_def, rule ballI)
  fix y assume y: "y\<in>X-{x}"
  have yx: "y\<in>X" using y by blast
  obtain w where w: "w\<in>smallv(B)" and sw: "vsupp(B,w)\<subseteq>cons(b,S)"
    and hw: "\<forall>t\<in>X. h(t,w)=(if t=y then u1 else z0)"
    using bspec[OF s[unfolded singles_def] yx] by blast
  note vt=sv_fun[OF v] and wt=sv_fun[OF w]
  obtain a where a: "a\<in>K" and solve: "a*\<^sub>k(v`b)=w`b"
    using km_solve[OF v_at[OF vt b] live v_at[OF wt b]] by blast
  let ?d="vdiff(B,w,vscale(B,a,v))"
  note m=sv_m[OF a v] and d=sv_d[OF w m]
  have sb: "vsupp(B,?d)\<subseteq>S"
  proof -
    have low: "vsupp(B,?d)\<subseteq>cons(b,S)" using vs_diff_sub[of B w "vscale(B,a,v)"] vs_scale_sub[OF a, of B v] l sw by blast
    have van: "?d`b=z0" by (simp only: vd_at[OF b] vm_at[OF b] solve ks_self[OF v_at[OF wt b]])
    show ?thesis using low van unfolding vsupp_def by blast
  qed
  have val: "\<forall>t\<in>X-{x}. h(t,?d)=(if t=y then u1 else z0)"
  proof (rule ballI)
    fix t assume t: "t\<in>X-{x}"
    have tx: "t\<in>X" and n: "t\<noteq>x" using t by blast+
    have f: "h(t,?d)=h(t,w)-\<^sub>ka*\<^sub>kh(t,v)"
      by (rule bspec[OF bspec[OF bspec[OF conjunct2[OF spec[OF r[unfolded local_reader_def]]] w] v] a])
    show "h(t,?d)=(if t=y then u1 else z0)"
      by (simp add: f bspec[OF id tx] bspec[OF hw tx] n a)
  qed
  show "\<exists>v\<in>smallv(B). vsupp(B,v)\<subseteq>S \<and> (\<forall>t\<in>X-{x}. h(t,v)=(if t=y then u1 else z0))"
    by (rule bexI[OF _ d], rule conjI[OF sb val])
qed



theorem independent_readings:
  assumes S: "S\<in>Fin(B)" and r: "local_reader(B,h)" and p: "singles(B,S,X,h)"
  shows "X \<lesssim> S"
  using S p
proof (induct S arbitrary: X rule: Fin_induct)
  case 0
  have "X=0"
  proof (rule equals0I)
    fix x assume x: "x\<in>X"
    obtain v where v: "v\<in>smallv(B)" and sub: "vsupp(B,v)\<subseteq>0"
      and hit: "\<forall>y\<in>X. h(y,v)=(if y=x then u1 else z0)"
      using bspec[OF "0.prems"[unfolded singles_def] x] by blast
    have a: "v=nullv(B)" by (rule iffD1[OF vs_empty[OF sv_fun[OF v]]], use sub in blast)
    have z: "h(x,nullv(B))=z0" by (rule conjunct1[OF spec[OF r[unfolded local_reader_def]]])
    have "u1=z0" using bspec[OF hit x] by (auto simp add: a z)
    thus False using k10 by contradiction
  qed
  thus ?case by (simp add: empty_lepollI)
next
  case (cons b S)
  note base=cons.hyps(1) and new=cons.hyps(3) and ih=cons.hyps(4)
  note p=cons.prems
  show ?case
  proof (cases "singles(B,S,X,h)")
    case True
    have more: "S \<lesssim> cons(b,S)" by (rule subset_imp_lepoll, blast)
    show ?thesis by (rule lepoll_trans[OF ih[OF True] more])
  next
    case False
    obtain x where x: "x\<in>X" and none: "\<not>(\<exists>v\<in>smallv(B). vsupp(B,v)\<subseteq>S \<and>
       (\<forall>y\<in>X. h(y,v)=(if y=x then u1 else z0)))"
      using False unfolding singles_def by blast
    obtain v where v: "v\<in>smallv(B)" and sub: "vsupp(B,v)\<subseteq>cons(b,S)"
      and hit: "\<forall>y\<in>X. h(y,v)=(if y=x then u1 else z0)"
      using bspec[OF p[unfolded singles_def] x] by blast
    have live: "v`b\<noteq>z0"
    proof
      assume z: "v`b=z0"
      have n: "vsupp(B,v)\<subseteq>S" using z sub unfolding vsupp_def by blast
      show False by (rule notE[OF none], rule bexI[OF _ v], rule conjI[OF n hit])
    qed
    note small=ih[OF reader_pivot[OF r p base x v live sub hit]]
    have eq: "X=cons(x,X-{x})" using x by blast
    show ?thesis by (subst eq, rule cons_lepoll_cong[OF small new])
  qed
qed

end

end
