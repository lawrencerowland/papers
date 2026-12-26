theory Linear_Space
 imports Finite_Coordinates
begin

section \<open>Abstract vector spaces and finite expansions\<close>

context word_field
begin

definition vector_structure :: "[i,i,i,i]\<Rightarrow>o" where
  "vector_structure(V,org,P,R) \<equiv> org\<in>V \<and> P\<in>V\<times>V -> V \<and> R\<in>K\<times>V -> V \<and>
    (\<forall>v\<in>V. P`\<langle>v,org\<rangle>=v \<and> P`\<langle>v,R`\<langle>negK(u1),v\<rangle>\<rangle>=org \<and> R`\<langle>u1,v\<rangle>=v \<and> R`\<langle>z0,v\<rangle>=org) \<and>
    (\<forall>v\<in>V. \<forall>w\<in>V. P`\<langle>v,w\<rangle>=P`\<langle>w,v\<rangle> \<and>
       (\<forall>x\<in>V. P`\<langle>P`\<langle>v,w\<rangle>,x\<rangle>=P`\<langle>v,P`\<langle>w,x\<rangle>\<rangle>)) \<and>
    (\<forall>a\<in>K. R`\<langle>a,org\<rangle>=org \<and>
        (\<forall>v\<in>V. (\<forall>w\<in>V. R`\<langle>a,P`\<langle>v,w\<rangle>\<rangle>=P`\<langle>R`\<langle>a,v\<rangle>,R`\<langle>a,w\<rangle>\<rangle>) \<and>
         (\<forall>b\<in>K. R`\<langle>a+\<^sub>kb,v\<rangle>=P`\<langle>R`\<langle>a,v\<rangle>,R`\<langle>b,v\<rangle>\<rangle> \<and> R`\<langle>a*\<^sub>kb,v\<rangle>=R`\<langle>a,R`\<langle>b,v\<rangle>\<rangle>)))"

definition vsubtraction :: "[i,i,i,i]\<Rightarrow>i" where
  "vsubtraction(P,R,x,y) \<equiv> P`\<langle>x,R`\<langle>negK(u1),y\<rangle>\<rangle>"

definition combine :: "[i,i,i,i,i,i]\<Rightarrow>i" where
  "combine(V,org,P,R,c,S) \<equiv>
     tally(S,org,\<lambda>v y. if y\<in>V then P`\<langle>R`\<langle>c`v,v\<rangle>,y\<rangle> else y)"

text \<open>The coefficient word c has finite support. Terms with coefficient
zero are absent. Adding terms in any order gives the same value.\<close>

definition hamel :: "[i,i,i,i,i]\<Rightarrow>o" where
  "hamel(V,org,P,R,B) \<equiv> B\<subseteq>V \<and>
     (\<forall>x\<in>V. \<exists>!c. c\<in>smallv(B) \<and> combine(V,org,P,R,c,vsupp(B,c))=x)"

definition finite_dimension :: "[i,i,i,i]\<Rightarrow>o" where
  "finite_dimension(V,org,P,R) \<equiv> \<exists>B. Finite(B) \<and> hamel(V,org,P,R,B)"

end

locale vector_ops = word_field +
  fixes V org P R :: i
  assumes vlaws: "vector_structure(V,org,P,R)"
begin

abbreviation vadd :: "[i,i]\<Rightarrow>i" (infixl \<open>+\<^sub>v\<close> 65) where "x+\<^sub>vy \<equiv> P`\<langle>x,y\<rangle>"
abbreviation vact :: "[i,i]\<Rightarrow>i" (infixl \<open>*\<^sub>v\<close> 70) where "a*\<^sub>vx \<equiv> R`\<langle>a,x\<rangle>"
abbreviation vminus :: "[i,i]\<Rightarrow>i" (infixl \<open>-\<^sub>v\<close> 65) where "x-\<^sub>vy \<equiv> vsubtraction(P,R,x,y)"
abbreviation lincomb where "lincomb(c,S) \<equiv> combine(V,org,P,R,c,S)"
abbreviation expansion where "expansion(B,c) \<equiv> lincomb(c,vsupp(B,c))"

lemma origin [simp]: "org\<in>V" using vlaws unfolding vector_structure_def by blast
lemma add_op: "P\<in>V\<times>V -> V" using vlaws unfolding vector_structure_def by blast
lemma scale_op: "R\<in>K\<times>V -> V" using vlaws unfolding vector_structure_def by blast
lemma add_closed [simp]: "\<lbrakk>v\<in>V; w\<in>V\<rbrakk> \<Longrightarrow> v+\<^sub>vw\<in>V" by (rule apply_type[OF add_op SigmaI], assumption+)
lemma scale_closed [simp]: "\<lbrakk>a\<in>K; v\<in>V\<rbrakk> \<Longrightarrow> a*\<^sub>vv\<in>V" by (rule apply_type[OF scale_op SigmaI], assumption+)

lemma elementary:
  assumes v: "v\<in>V"
  shows "v+\<^sub>vorg=v" "v+\<^sub>v(negK(u1)*\<^sub>vv)=org" "u1*\<^sub>vv=v" "z0*\<^sub>vv=org"
  using bspec[OF conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF vlaws[unfolded vector_structure_def]]]]] v] by blast+
lemmas add_origin [simp]=elementary(1)
lemmas add_opp [simp]=elementary(2)
lemmas act_one [simp]=elementary(3)
lemmas act_zero [simp]=elementary(4)

lemmas space_last=conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF vlaws[unfolded vector_structure_def]]]]]
lemmas sum_rules=bspec[OF bspec[OF conjunct1[OF space_last]]]
lemmas prod_rules=bspec[OF conjunct2[OF space_last]]
lemmas prod_at=bspec[OF conjunct2[OF prod_rules]]
lemmas prod_pair=bspec[OF conjunct2[OF prod_at]]
lemma sum_sym: "\<lbrakk>v\<in>V; w\<in>V\<rbrakk> \<Longrightarrow> v+\<^sub>vw=w+\<^sub>vv" using vlaws unfolding vector_structure_def by blast
lemma sum_assoc: "\<lbrakk>v\<in>V; w\<in>V; x\<in>V\<rbrakk> \<Longrightarrow> (v+\<^sub>vw)+\<^sub>vx=v+\<^sub>v(w+\<^sub>vx)" by (rule bspec[OF conjunct2[OF sum_rules]], assumption+)
lemma act_origin [simp]: "a\<in>K \<Longrightarrow> a*\<^sub>vorg=org" by (rule conjunct1[OF prod_rules], assumption)
lemma act_plus: "\<lbrakk>a\<in>K; v\<in>V; w\<in>V\<rbrakk> \<Longrightarrow> a*\<^sub>v(v+\<^sub>vw)=(a*\<^sub>vv)+\<^sub>v(a*\<^sub>vw)" by (rule bspec[OF conjunct1[OF prod_at]], assumption+)
lemma plus_act: "\<lbrakk>a\<in>K; b\<in>K; v\<in>V\<rbrakk> \<Longrightarrow> (a+\<^sub>kb)*\<^sub>vv=(a*\<^sub>vv)+\<^sub>v(b*\<^sub>vv)" by (rule conjunct1[OF prod_pair], assumption+)
lemma act_assoc: "\<lbrakk>a\<in>K; b\<in>K; v\<in>V\<rbrakk> \<Longrightarrow> (a*\<^sub>kb)*\<^sub>vv=a*\<^sub>v(b*\<^sub>vv)" by (rule conjunct2[OF prod_pair], assumption+)

lemma origin_add [simp]: "v\<in>V \<Longrightarrow> org+\<^sub>vv=v" by (subst sum_sym, simp_all)
lemma opp_add [simp]: "v\<in>V \<Longrightarrow> (negK(u1)*\<^sub>vv)+\<^sub>vv=org" by (subst sum_sym, simp_all)
lemma minus_closed [simp]: "\<lbrakk>x\<in>V; y\<in>V\<rbrakk> \<Longrightarrow> x-\<^sub>vy\<in>V" unfolding vsubtraction_def by simp
lemma minus_restore [simp]:
  assumes x: "x\<in>V" and y: "y\<in>V"
  shows "(x-\<^sub>vy)+\<^sub>vy=x" unfolding vsubtraction_def by (subst sum_assoc, simp_all add: x y)

lemma sum_lcomm:
  assumes v: "v\<in>V" and w: "w\<in>V" and x: "x\<in>V"
  shows "v+\<^sub>v(w+\<^sub>vx)=w+\<^sub>v(v+\<^sub>vx)" by (subst sum_assoc[OF v w x,symmetric], subst sum_sym[OF v w], rule sum_assoc[OF w v x])
lemma sums_cross:
  assumes v: "v\<in>V" and w: "w\<in>V" and x: "x\<in>V" and y: "y\<in>V"
  shows "(v+\<^sub>vw)+\<^sub>v(x+\<^sub>vy)=(v+\<^sub>vx)+\<^sub>v(w+\<^sub>vy)"
  by (simp only: sum_assoc[OF v w add_closed[OF x y]] sum_assoc[OF v x add_closed[OF w y]]
        sum_lcomm[OF w x y])

end

end
