theory Row_Transfer
 imports Row_Files
begin


section \<open>A lower bound on changed rows supplies a Hamming bound\<close>

lemma row_cost_bound:
  assumes lo: "D \<lesssim> S" and inc: "S\<subseteq>P\<union>Q" and p: "Finite(P)" and q: "Finite(Q)"
  shows "D \<lesssim> |P| #+ |Q|"
proof -
  have f: "Finite(P\<union>Q)" by (rule Finite_Un[OF p q])
  obtain r where r: "well_ord(P\<union>Q,r)" using Finite_imp_well_ord[OF f] by blast
  have u: "P\<union>Q \<lesssim> |P\<union>Q|"
    by (rule eqpoll_imp_lepoll[OF eqpoll_sym[OF well_ord_cardinal_eqpoll[OF r]]])
  have c: "|P\<union>Q| \<le> |P| #+ |Q|" by (subst card_Un_Int[OF p q], rule add_le_self, rule Finite_cardinal_in_nat[OF f])
  show ?thesis by (rule lepoll_trans[OF lo lepoll_trans[OF subset_imp_lepoll[OF inc]
      lepoll_trans[OF u subset_imp_lepoll[OF le_imp_subset[OF c]]]]])
qed

lemma selector_close:
  "\<lbrakk>word_selector(I,D,s); f\<in>I -> D\<rbrakk> \<Longrightarrow> s`f\<in>chart(I,D,f)"
  unfolding word_selector_def by blast

lemma selector_agree:
  assumes s: "word_selector(I,D,s)" and f: "f\<in>I -> D" and g: "g\<in>I -> D" and d: "Finite(mismatch(I,f,g))"
  shows "s`f=s`g"
proof -
  have c: "g\<in>chart(I,D,f)" using g d unfolding chart_def by blast
  show ?thesis using s f c unfolding word_selector_def by (blast 6)
qed

definition ordered_selection :: o where
  "ordered_selection \<equiv> (\<forall>I D. wo_set(I) \<longrightarrow> D\<noteq>0 \<longrightarrow> (\<exists>s. word_selector(I,D,s)))"

definition power_selection :: o where
  "power_selection \<equiv> (\<forall>X D. (\<exists>A. wo_set(A) \<and> X \<lesssim> Pow(A)) \<longrightarrow> D\<noteq>0 \<longrightarrow> (\<exists>s. word_selector(X,D,s)))"

lemma ordered_get:
  "\<lbrakk>ordered_selection; wo_set(I); a\<in>D\<rbrakk> \<Longrightarrow> \<exists>s. word_selector(I,D,s)"
  unfolding ordered_selection_def by blast

lemma power_get:
  "\<lbrakk>power_selection; wo_set(I); X \<lesssim> Pow(I); a\<in>D\<rbrakk> \<Longrightarrow> \<exists>s. word_selector(X,D,s)"
  unfolding power_selection_def by blast

theorem row_transfer:
  fixes M :: "i\<Rightarrow>i"
  assumes ord: "ordered_selection" and w: "wo_set(T)" and a: "a\<in>A"
    and columns: "\<And>x. x\<in>X -> A \<Longrightarrow> column_finite(B,T,R,z,M(x))"
    and finite: "\<And>x y. \<lbrakk>x\<in>X -> A; y\<in>chart(X,A,x)\<rbrakk> \<Longrightarrow> Finite(mismatch(B,M(x),M(y)))"
    and lower: "\<And>x y. \<lbrakk>x\<in>X -> A; y\<in>chart(X,A,x)\<rbrakk> \<Longrightarrow> mismatch(X,x,y) \<lesssim> mismatch(B,M(x),M(y))"
  shows "\<exists>s. word_selector(X,A,s)"
proof -
  obtain r where r: "well_ord(T,r)" using w unfolding wo_set_def by blast
  let ?D="file_type(B,T,R)"
  obtain s where s: "word_selector(T,?D,s)" using ordered_get[OF ord w file_type_inhabited[of B T R]] by blast
  let ?p="\<lambda>x. row_files(B,T,r,z,M(x))"
  let ?c="\<lambda>x. cost_set(T,?p(x),s`?p(x))"
  let ?h="\<lambda>x\<in>X -> A. |?c(x)|"
  have p: "\<And>x. x\<in>X -> A \<Longrightarrow> ?p(x)\<in>T -> ?D" by (rule row_files_type[OF columns], assumption)
  have f: "\<And>x. x\<in>X -> A \<Longrightarrow> Finite(?c(x))" by (rule cost_finite[OF p selector_close[OF s p]], assumption+)
  have h: "length_bound(X,A,?h)"
  proof (unfold length_bound_def, rule conjI)
    show "?h\<in>(X -> A) -> nat" by (rule lam_type, rule Finite_cardinal_in_nat[OF f], assumption)
    show "\<forall>x\<in>X -> A. \<forall>y\<in>chart(X,A,x). mismatch(X,x,y) \<lesssim> ?h`x #+ ?h`y"
    proof (intro ballI)
      fix x y assume x: "x\<in>X -> A" and c: "y\<in>chart(X,A,x)"
      note y=chart_word[OF c]
      have eq: "s`?p(x)=s`?p(y)"
        by (rule selector_agree[OF s p[OF x] p[OF y] files_stable[OF finite[OF x c]]])
      have inc: "mismatch(B,M(x),M(y))\<subseteq>?c(x)\<union>?c(y)"
        by (subst eq, rule charged_rows[OF r columns[OF x] columns[OF y]])
      show "mismatch(X,x,y) \<lesssim> ?h`x #+ ?h`y"
        by (simp only: beta[OF x] beta[OF y] row_cost_bound[OF lower[OF x c] inc f[OF x] f[OF y]])
    qed
  qed
  show ?thesis by (rule exI, rule heights_select_words[OF h a])
qed

end
