section \<open>Putting a prescribed translate in the actual generic\<close>
theory Actual_Placement imports Spare_Columns
begin

text \<open>The conditions p and q can disagree off E. Only the part of p
  on the fixed rows is required of q. A translate of p must be able
  to coexist with any such q, including one mentioning both the
  source and target of the prescribed row movement.\<close>

definition base_part :: "[i,i]\<Rightarrow>i" where
  "base_part(E,p) \<equiv> {z\<in>p. fst(fst(fst(z)))\<in>E}"

lemma inside_rows:
  assumes a: "a\<in>(I\<times>U)\<times>B" and h: "\<forall>j\<in>U. t`j\<notin>U"
    and b: "shifted(E,r,t,a)\<in>(I\<times>U)\<times>B"
  shows "fst(fst(a))\<in>E"
proof (rule ccontr)
  assume v: "fst(fst(a))\<notin>E"
  have y: "snd(fst(a))\<in>U" using a by auto
  have n: "t`snd(fst(a))\<notin>U" by (rule bspec[OF h y])
  show False using b by (simp add: shifted_def v n)
qed

theorem place_pattern:
  assumes p: "function(p)" and q: "function(q)" and b: "base_part(E,p)\<subseteq>q"
    and k: "p\<subseteq>((I\<times>U)\<times>B)\<times>Z" "q\<subseteq>((I\<times>U)\<times>B)\<times>Z"
    and u: "U\<subseteq>J" and f: "f\<in>inj(U,J-U)" and r: "r\<in>bij(I,I)"
  shows "\<exists>t\<in>bij(J,J). function(q\<union>shifted_assignment(E,r,t,p))"
proof -
  let ?A = "(I\<times>U)\<times>B"
  obtain t where t: "t\<in>bij(J,J)" and h: "\<forall>j\<in>U. t`j\<notin>U"
    and s: "function(p\<union>shifted_assignment(E,r,t,p))"
    using spare_overlap[OF p k(1) u f r, where E=E] by blast
  let ?W = "shifted_assignment(E,r,t,p)"
  have m: "function(?W)" using s unfolding function_def by blast
  have c: "\<And>x y z. \<lbrakk>\<langle>x,y\<rangle>\<in>q; \<langle>x,z\<rangle>\<in>?W\<rbrakk> \<Longrightarrow> y=z"
  proof -
    fix x y z assume i: "\<langle>x,y\<rangle>\<in>q" and j: "\<langle>x,z\<rangle>\<in>?W"
    have l: "x\<in>?A" using subsetD[OF k(2) i] by simp
    obtain a where a: "a\<in>?A" "\<langle>a,z\<rangle>\<in>p" "x=shifted(E,r,t,a)" using shiftedD[OF j k(1)] by blast
    have v: "shifted(E,r,t,a)\<in>?A" using l a(3) by simp
    have w: "fst(fst(a))\<in>E" by (rule inside_rows[OF a(1) h v])
    have d: "x=a" by (rule trans[OF a(3) shifted_overlap[OF a(1) h v]])
    have l: "\<langle>a,z\<rangle>\<in>base_part(E,p)" by (simp add: base_part_def a(2) w)
    have g: "\<langle>x,z\<rangle>\<in>q" by (subst d, rule subsetD[OF b l])
    show "y=z" using q i g unfolding function_def by blast
  qed
  show ?thesis by (rule bexI[OF _ t], use q m c in \<open>unfold function_def, blast\<close>)
qed

definition placements :: "[i,i,i,i,i]\<Rightarrow>i" where
  "placements(P,p,E,r,T) \<equiv> {w\<in>P. \<exists>t\<in>T. shifted_assignment(E,r,t,p)\<subseteq>w}"

definition dense_below_pattern :: "[i,i,i]\<Rightarrow>o" where
  "dense_below_pattern(P,b,D) \<equiv> \<forall>q\<in>P. b\<subseteq>q \<longrightarrow> (\<exists>v\<in>D. q\<subseteq>v)"

text \<open>small is the supply of spare columns for two conditions. closed
  is closure under admissible compatible unions. Both cardinal bounds
  in the paper are proved in the ground with choice.\<close>

theorem dense_placements:
  assumes p: "p\<in>P" and r: "r\<in>bij(I,I)"
    and valid: "\<And>s. s\<in>P \<Longrightarrow> function(s)"
    and small: "\<And>q. q\<in>P \<Longrightarrow> \<exists>U\<in>Pow(J). inj(U,J-U)\<noteq>0 \<and>
            p\<subseteq>((I\<times>U)\<times>B)\<times>Z \<and> q\<subseteq>((I\<times>U)\<times>B)\<times>Z"
    and closed: "\<And>q t. \<lbrakk>q\<in>P; t\<in>bij(J,J); function(q\<union>shifted_assignment(E,r,t,p))\<rbrakk>
            \<Longrightarrow> q\<union>shifted_assignment(E,r,t,p)\<in>P"
  shows "dense_below_pattern(P,base_part(E,p),placements(P,p,E,r,bij(J,J)))"
proof (unfold dense_below_pattern_def, intro ballI impI)
  fix q assume q: "q\<in>P" and b: "base_part(E,p)\<subseteq>q"
  obtain U where u: "U\<subseteq>J" "inj(U,J-U)\<noteq>0" and k: "p\<subseteq>((I\<times>U)\<times>B)\<times>Z" "q\<subseteq>((I\<times>U)\<times>B)\<times>Z"
    using small[OF q] by blast
  obtain f where f: "f\<in>inj(U,J-U)" using u(2) by blast
  obtain t where t: "t\<in>bij(J,J)" "function(q\<union>shifted_assignment(E,r,t,p))"
    using place_pattern[OF valid[OF p] valid[OF q] b k u(1) f r] by blast
  have i: "q\<union>shifted_assignment(E,r,t,p)\<in>placements(P,p,E,r,bij(J,J))"
    by (unfold placements_def, rule CollectI[OF closed[OF q t]], rule bexI[OF _ t(1)], rule Un_upper2)
  show "\<exists>v\<in>placements(P,p,E,r,bij(J,J)). q\<subseteq>v" by (rule bexI[OF _ i], rule Un_upper1)
qed

definition avoidance :: "[i,i]\<Rightarrow>i" where
  "avoidance(P,b) \<equiv> {q\<in>P. \<not>(\<exists>w\<in>P. q\<subseteq>w \<and> b\<subseteq>w)}"

lemma dense_or_avoids:
  assumes d: "dense_below_pattern(P,b,D)"
  shows "dense_below_pattern(P,0,D\<union>avoidance(P,b))"
proof (unfold dense_below_pattern_def, intro ballI impI)
  fix p assume p: "p\<in>P" and "0\<subseteq>p"
  show "\<exists>v\<in>D\<union>avoidance(P,b). p\<subseteq>v"
  proof (cases "\<exists>w\<in>P. p\<subseteq>w \<and> b\<subseteq>w")
    case True
    then obtain w where w: "w\<in>P" "p\<subseteq>w" "b\<subseteq>w" by blast
    obtain v where v: "v\<in>D" "w\<subseteq>v" using mp[OF bspec[OF d[unfolded dense_below_pattern_def] w(1)] w(3)] by blast
    show ?thesis by (rule bexI[where x=v], rule subset_trans[OF w(2) v(2)], use v(1) in blast)
  next
    case False
    have h: "p\<in>avoidance(P,b)" by (unfold avoidance_def, rule CollectI, rule p, rule False)
    show ?thesis by (rule bexI[where x=p], rule subset_refl, use h in blast)
  qed
qed

lemma meet_below:
  assumes b: "b\<in>G" and d: "dense_below_pattern(P,b,D)"
    and old: "D\<union>avoidance(P,b)\<in>K"
    and meet: "\<And>A. \<lbrakk>A\<in>K; dense_below_pattern(P,0,A)\<rbrakk> \<Longrightarrow> G\<inter>A\<noteq>0"
    and dir: "\<And>s q. \<lbrakk>s\<in>G; q\<in>G\<rbrakk> \<Longrightarrow> \<exists>v\<in>P. s\<subseteq>v \<and> q\<subseteq>v"
  shows "G\<inter>D\<noteq>0"
proof -
  obtain q where q: "q\<in>G" "q\<in>D\<union>avoidance(P,b)" using meet[OF old dense_or_avoids[OF d]] by blast
  have h: "\<exists>v\<in>P. q\<subseteq>v \<and> b\<subseteq>v" by (rule dir[OF q(1) b])
  have "q\<in>D" using h q(2) unfolding avoidance_def by blast
  then show ?thesis using q(1) by blast
qed

text \<open>The first two theorems about placement are used in the ground.
  Here T is the fixed ground set of permitted permutations. It need
  not comprise all permutations of J in the outer universe. K is a
  stock of ground dense-set candidates. Only the enlargement by
  incompatible conditions has to be a member of K.\<close>

theorem actual_placement:
  assumes den: "dense_below_pattern(P,base_part(E,p),placements(P,p,E,r,T))"
    and old: "placements(P,p,E,r,T)\<union>avoidance(P,base_part(E,p))\<in>K"
    and meet: "\<And>D. \<lbrakk>D\<in>K; dense_below_pattern(P,0,D)\<rbrakk> \<Longrightarrow> G\<inter>D\<noteq>0"
    and pg: "p\<in>G" and bp: "base_part(E,p)\<in>P"
    and dir: "\<And>s q. \<lbrakk>s\<in>G; q\<in>G\<rbrakk> \<Longrightarrow> \<exists>v\<in>P. s\<subseteq>v \<and> q\<subseteq>v"
    and up: "\<And>q s. \<lbrakk>q\<in>G; s\<in>P; s\<subseteq>q\<rbrakk> \<Longrightarrow> s\<in>G"
    and perm: "\<And>t. t\<in>T \<Longrightarrow> shifted_assignment(E,r,t,p)\<in>P"
  shows "\<exists>t\<in>T. shifted_assignment(E,r,t,p)\<in>G"
proof -
  have b: "base_part(E,p)\<in>G" by (rule up[OF pg bp], unfold base_part_def, blast)
  obtain q where q: "q\<in>G" "q\<in>placements(P,p,E,r,T)" using meet_below[OF b den old meet dir] by blast
  obtain t where t: "t\<in>T" "shifted_assignment(E,r,t,p)\<subseteq>q"
    using q(2) unfolding placements_def by blast
  show ?thesis by (rule bexI[OF _ t(1)], rule up[OF q(1) perm[OF t(1)] t(2)])
qed

end
