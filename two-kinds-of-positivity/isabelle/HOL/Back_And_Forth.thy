theory Back_And_Forth
  imports Long_Chains
begin

section \<open>Extending the partial isomorphism to the entire column\<close>

context column
begin

definition matches :: "('v \<times> 'v) \<Rightarrow> ('v \<times> 'v) \<Rightarrow> bool" where
  "matches p q \<longleftrightarrow> (fst p = fst q \<longleftrightarrow> snd p = snd q) \<and>
    l (fst p) = l (snd p) \<and> r (fst p) (fst q) = r (snd p) (snd q)"

lemma exchange: "together matches S \<Longrightarrow> together matches (prod.swap ` S)"
  by (auto simp: matches_def together_def)

lemma forth:
  assumes ct: "countable S" and iso: "together matches S"
    and top: "\<And>v. l v = 0 \<Longrightarrow> v \<in> fst ` S"
  shows "\<exists>T. countable T \<and> together matches T \<and> S \<subseteq> T \<and> x \<in> fst ` T"
proof (cases "x \<in> fst ` S")
  case True then show ?thesis using ct iso by blast
next
  case False
  let ?P = "\<lambda>y. \<exists>u. (u,y)\<in>S \<and> r x u"
  have pos: "0 < l x" using False top by (auto intro: Nat.gr0I)
  have ct': "countable (snd ` S)" by (rule countable_image[OF ct])
  have near': "\<And>y. y\<in>snd ` S \<Longrightarrow> ?P y \<Longrightarrow> near (l x) (l y)"
  proof -
    fix y assume "?P y"
    then obtain u where u: "(u,y)\<in>S" "r x u" by blast
    have "matches (u,y) (u,y)" using iso u unfolding together_def by blast
    then have "l y = l u" by (simp add: matches_def)
    then show "near (l x) (l y)" using local_edge[OF u(2)] by simp
  qed
  have "\<exists>z. z \<notin> snd ` S \<and> l z = l x \<and> (\<forall>y\<in>snd ` S. r z y = ?P y)"
    by (rule fresh[OF pos levels ct' ct']) (rule near', assumption+)
  then obtain z where z: "z \<notin> snd ` S" "l z = l x" "\<forall>y\<in>snd ` S. r z y = ?P y" by blast
  have adj: "\<And>p. p\<in>S \<Longrightarrow> r z (snd p) = r x (fst p)"
  proof -
    fix p assume p: "p\<in>S"
    have e: "r z (snd p) = ?P (snd p)" using z(3) p by simp
    have unique: "\<And>u. (u,snd p)\<in>S \<Longrightarrow> u = fst p"
    proof -
      fix u assume "(u,snd p)\<in>S"
      then have "matches (u,snd p) p" using p iso unfolding together_def by blast
      then show "u = fst p" unfolding matches_def by simp
    qed
    show "r z (snd p) = r x (fst p)"
      unfolding e using unique p by (auto intro!: exI[of _ "fst p"])
  qed
  have rev: "\<And>p. p\<in>S \<Longrightarrow> r (snd p) z = r (fst p) x" by (metis adj symm)
  have both: "\<And>p. p\<in>S \<Longrightarrow> l (fst p) = l (snd p)"
    using iso unfolding together_def matches_def by blast
  have new: "together matches (insert (x,z) S)"
    using iso False z(1,2) adj rev both unfolding together_def matches_def by auto
  show ?thesis by (intro exI[of _ "insert (x,z) S"]) (use ct new in auto)
qed

lemma backward_step:
  assumes ct: "countable S" and iso: "together matches S"
    and top: "\<And>v. l v = 0 \<Longrightarrow> v \<in> snd ` S"
  shows "\<exists>T. countable T \<and> together matches T \<and> S \<subseteq> T \<and> x \<in> snd ` T"
proof -
  have tops: "\<And>v. l v = 0 \<Longrightarrow> v \<in> fst ` (prod.swap ` S)" using top by force
  obtain T where t: "countable T" "together matches T" "prod.swap ` S \<subseteq> T" "x \<in> fst ` T"
    using forth[where x=x, OF countable_image[OF ct] exchange[OF iso]] tops by blast
  have sub: "S \<subseteq> prod.swap ` T" using image_mono[OF t(3), of prod.swap] by (simp add: image_image)
  have inT: "x \<in> snd ` (prod.swap ` T)" using t(4) by force
  show ?thesis using countable_image[OF t(1)] exchange[OF t(2)] sub inT by blast
qed
theorem extend_partial_iso:
  fixes e :: "'i::wellorder \<Rightarrow> 'v"
  assumes small: "\<And>i::'i. countable {..<i}" and onto: "surj e"
    and ct: "countable X" and base: "exhibits l r l r X f"
    and domain: "\<And>v. l v = 0 \<Longrightarrow> v \<in> X" and ran: "\<And>v. l v = 0 \<Longrightarrow> v \<in> f ` X"
  shows "\<exists>g. bij g \<and> exhibits l r l r UNIV g \<and> (\<forall>v\<in>X. g v = f v)"
proof -
  let ?S = "(\<lambda>v. (v,f v)) ` X"
  let ?W = "\<lambda>i C. e i \<in> fst ` C \<and> e i \<in> snd ` C"
  have sc: "countable ?S" using ct by simp
  have sm: "together matches ?S"
    using base by (auto simp: together_def matches_def exhibits_def inj_on_def)
  have step: "\<And>i C. countable C \<Longrightarrow> together matches C \<Longrightarrow> ?S \<subseteq> C \<Longrightarrow>
    \<exists>U. countable U \<and> together matches U \<and> C \<subseteq> U \<and> ?W i U"
  proof -
    fix i C assume C: "countable C" "together matches C" "?S \<subseteq> C"
    have top: "\<And>v. l v = 0 \<Longrightarrow> v \<in> fst ` C"
      using domain image_mono[OF C(3), of fst] by (simp add: image_image) blast
    obtain T where T: "countable T" "together matches T" "C \<subseteq> T" "e i \<in> fst ` T"
      using forth[OF C(1,2), of "e i"] top by blast
    have sub: "?S \<subseteq> T" using C(3) T(3) by blast
    have top': "\<And>v. l v = 0 \<Longrightarrow> v \<in> snd ` T"
      using ran image_mono[OF sub, of snd] by (simp add: image_image) blast
    obtain U where U: "countable U" "together matches U" "T \<subseteq> U" "e i \<in> snd ` U"
      using backward_step[OF T(1,2), of "e i"] top' by blast
    then show "\<exists>U. countable U \<and> together matches U \<and> C \<subseteq> U \<and> ?W i U"
      using T(3,4) by blast
  qed
  have "\<exists>D. together matches D \<and> ?S \<subseteq> D \<and> (\<forall>i. ?W i D)"
    by (rule long_chain[OF small sc sm, where W="?W"]) (rule step, assumption+, blast)
  then obtain D where D: "together matches D" "?S \<subseteq> D" "\<forall>i. ?W i D" by blast
  have full: "\<And>x. x\<in>fst ` D \<and> x\<in>snd ` D" using D(3) onto unfolding surj_def by metis
  have "\<forall>x. \<exists>y. (x,y) \<in> D"
    using full by (metis imageE prod.collapse)
  then obtain g where g: "\<And>x. (x,g x)\<in>D" by metis
  have pair: "\<And>x y. matches (x,g x) (y,g y)" using D(1) g unfolding together_def by blast
  have ext: "exhibits l r l r UNIV g" using pair by (auto simp: exhibits_def matches_def inj_on_def)
  have single: "\<And>x y. (x,y)\<in>D \<Longrightarrow> g x = y"
  proof -
    fix x y assume "(x,y)\<in>D"
    then have "matches (x,g x) (x,y)" using D(1) g unfolding together_def by blast
    then show "g x = y" by (simp add: matches_def)
  qed
  have keeps: "\<forall>v\<in>X. g v = f v" using single D(2) by auto
  have sur: "surj g"
  proof (unfold surj_def, intro allI)
    fix y
    obtain p where p: "p\<in>D" "y = snd p" using full[of y] by blast
    have "g (fst p) = snd p" by (rule single) (simp add: p)
    then show "\<exists>x. y = g x" using p by metis
  qed
  have "bij g" using sur ext by (simp add: bij_def exhibits_def)
  then show ?thesis using ext keeps by blast
qed

text \<open>S may include extra vertices. A leaf outside S can be included in L
  even if no bit has yet been specified at that address.\<close>

theorem fresh_leaf_motion:
  fixes e :: "'i::wellorder \<Rightarrow> 'v"
  assumes small: "\<And>i::'i. countable {..<i}" and onto: "surj e"
    and ct: "countable S" "countable L" and base: "exhibits l r l r S f"
    and domain: "\<And>v. l v = 0 \<Longrightarrow> v \<in> S" and ran: "\<And>v. l v = 0 \<Longrightarrow> v \<in> f ` S"
    and leaves: "\<And>x. x\<in>L \<Longrightarrow> l x = h"
    and fixed: "\<And>x. x\<in>S \<Longrightarrow> l x = h \<Longrightarrow> f x = x"
  shows "\<exists>g. bij g \<and> exhibits l r l r UNIV g \<and> (\<forall>v\<in>S. g v = f v) \<and>
           (\<forall>x\<in>L-S. g x \<notin> L) \<and> (\<forall>x\<in>L. g x \<in> L \<longrightarrow> g x = x)"
proof -
  have ct': "countable (S \<union> L)" using ct by simp
  have "\<exists>t. exhibits l r l r (S \<union> L) t \<and> (\<forall>x\<in>S. t x = f x) \<and> (\<forall>x\<in>(S\<union>L)-S. t x \<notin> L)"
    by (rule countable_diagram[OF ct' ct(2) _ base])
       (auto intro: Nat.gr0I levels symm local_edge dest: domain simp: symm)
  then obtain t where t: "exhibits l r l r (S \<union> L) t" "\<forall>x\<in>S. t x = f x"
    "\<forall>x\<in>(S\<union>L)-S. t x \<notin> L" by blast
  have tr: "\<And>v. l v = 0 \<Longrightarrow> v \<in> t ` (S \<union> L)" using ran t(2) by force
  have "\<exists>g. bij g \<and> exhibits l r l r UNIV g \<and> (\<forall>v\<in>S\<union>L. g v = t v)"
    by (rule extend_partial_iso[OF small onto ct' t(1)]) (auto intro: domain tr)
  then obtain g where g: "bij g" "exhibits l r l r UNIV g" "\<forall>v\<in>S\<union>L. g v = t v" by blast
  have out: "\<forall>x\<in>L-S. g x \<notin> L" using g(3) t(3) by auto
  have same: "\<forall>x\<in>S. g x = f x" using t(2) g(3) by auto
  have ins: "\<forall>x\<in>L. g x \<in> L \<longrightarrow> g x = x" proof (intro ballI impI)
    fix x assume x: "x \<in> L" "g x \<in> L"
    then have "x \<in> S" using out by blast
    then show "g x = x" using same fixed[of x] leaves[OF x(1)] by simp
  qed
  show ?thesis using g(1,2) same out ins by blast
qed

end
end
