theory Bounded_Space
 imports Probe_Completion Slot_Spaces Mask_Words
begin

context real_field
begin

section \<open>All bounded functions with the uniform norm\<close>

definition bounded_words :: "i\<Rightarrow>i" where
  "bounded_words(I) \<equiv> {v\<in>I -> K. \<exists>b. z0\<le>\<^sub>kb \<and> (\<forall>t\<in>I. mag(v`t)\<le>\<^sub>kb)}"

lemma bounded_banach:
  shows "\<exists>N. banach_on(I,bounded_words(I),N)"
proof -
  interpret f: probes K z0 u1 plusK multK negK leK I I "\<lambda>v i. v`i"
    by (unfold_locales, rule v_at, assumption+, rule null_at, assumption, rule vp_at, assumption,
        rule vd_at, assumption, rule vm_at, assumption, rule bexI, rule ballI, rule refl, assumption, assumption)
  have h: "bounded_words(I)=f.capped" by (unfold bounded_words_def f.capped_def, rule refl)
  show ?thesis by (subst h, rule exI, rule f.capped_banach)
qed

lemma bounded_subspace: "subspace(I,bounded_words(I))" using bounded_banach[of I] unfolding banach_on_def by blast

lemma bounded_free:
  "function_bases \<Longrightarrow> free_on(I,bounded_words(I))" by (cut_tac I=I in bounded_banach, erule exE, rule function_free, assumption+)

lemma bounded_mem:
  "\<lbrakk>v\<in>I -> K; z0\<le>\<^sub>kb; \<And>i. i\<in>I \<Longrightarrow> mag(v`i)\<le>\<^sub>kb\<rbrakk> \<Longrightarrow> v\<in>bounded_words(I)"
  unfolding bounded_words_def by (rule CollectI, assumption, rule exI[where x=b], rule conjI, assumption, rule ballI, assumption)

lemma bounded_01:
  assumes h: "\<And>t. t\<in>I \<Longrightarrow> v`t=z0 \<or> v`t=u1" and v: "v\<in>I -> K"
  shows "v\<in>bounded_words(I)"
  by (rule bounded_mem[OF v kr_one], drule h, erule disjE, simp, simp)

lemma bounded_channel:
  assumes i: "i\<in>M" and g: "g\<in>J" and v: "v\<in>bounded_words(M\<times>J\<times>A)"
  shows "channel(A,v,i,g)\<in>bounded_words(A)"
proof -
  obtain b where b: "z0\<le>\<^sub>kb" and h: "\<forall>t\<in>M\<times>J\<times>A. mag(v`t)\<le>\<^sub>kb" using v unfolding bounded_words_def by blast
  note x=sb_fun[OF bounded_subspace v]
  have c: "channel(A,v,i,g)\<in>A -> K" unfolding channel_def by (rule lam_type, rule v_at[OF x triple_at[OF i g]], assumption)
  show ?thesis by (rule bounded_mem[OF c b], subst ch_at, assumption, rule bspec[OF h triple_at[OF i g]], assumption)
qed

lemma bounded_put:
  assumes w: "w\<in>bounded_words(A)"
  shows "put(M,J,A,h,g,w)\<in>bounded_words(M\<times>J\<times>A)"
proof -
  obtain b where b: "z0\<le>\<^sub>kb" and u: "\<forall>t\<in>A. mag(w`t)\<le>\<^sub>kb" using w unfolding bounded_words_def by blast
  note x=sb_fun[OF bounded_subspace w]
  have c: "put(M,J,A,h,g,w)\<in>M\<times>J\<times>A -> K"
    unfolding put_def by (rule lam_type, erule SigmaE, erule SigmaE, auto intro: v_at[OF x])
  show ?thesis
  proof (rule bounded_mem[OF c b])
    fix t assume t: "t\<in>M\<times>J\<times>A"
    obtain i k a where i: "i\<in>M" and k: "k\<in>J" and a: "a\<in>A" and e: "t=\<langle>i,k,a\<rangle>" using t by blast
    show "mag(put(M,J,A,h,g,w)`t)\<le>\<^sub>kb" by (subst e, subst put_at[OF i k a],
        cases "i=h \<and> k=g", subst if_P, assumption, rule bspec[OF u a], subst if_not_P, assumption, subst mag_0, rule b)
  qed
qed



lemma bounded_install: "install(M,J,A,P,f)\<in>bounded_words(M\<times>J\<times>A)"
  unfolding install_def by (rule bounded_01, (erule SigmaE, erule SigmaE, auto)[1], rule lam_type,
      erule SigmaE, erule SigmaE, auto)

lemma bounded_slot:
  "slot_space(M,J,A,bounded_words(A),bounded_words(M\<times>J\<times>A))"
  unfolding slot_space_def by (rule conjI[OF bounded_subspace conjI[OF bounded_subspace]],
     intro conjI ballI, rule bounded_channel, assumption+, rule bounded_put, assumption, rule bounded_install)

theorem has_slots:
  assumes h: "function_bases"
  shows "slot_spaces"
  unfolding slot_spaces_def by (rule allI, rule exI, intro allI impI, rule exI,
    rule conjI, rule bounded_slot, rule bounded_free[OF h])

lemma bounded_masks: "mask_host(X,A,bounded_words(X\<times>A))"
  unfolding mask_host_def by (intro ballI, rule bounded_01, unfold maskv_def, auto intro: lam_type)

theorem has_masks:
  assumes h: "function_bases"
  shows "\<exists>V. mask_host(X,A,V) \<and> free_on(X\<times>A,V)"
  by (rule exI[where x="bounded_words(X\<times>A)"], rule conjI[OF bounded_masks bounded_free[OF h]])

end

end
