section \<open>Reading a collapse from two colours\<close>
theory Two_Colours imports Finite_Labels
begin

text \<open>An element of rows(X,R) is a finite set of pairs. The vertices
  at one position form a finite clique. A rectangle is a pair of
  these assignments in the two colours, ordered by extension.\<close>

definition rows :: "[i,i]\<Rightarrow>i" where
  "rows(X,R) \<equiv> {p\<in>Fin(nat\<times>X). \<forall>n\<in>nat. \<forall>x\<in>X. \<forall>y\<in>X.
    \<langle>n,x\<rangle>\<in>p \<longrightarrow> \<langle>n,y\<rangle>\<in>p \<longrightarrow> x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R}"

definition extends_box :: "[i,i]\<Rightarrow>o" where
  "extends_box(q,p) \<equiv> fst(p)\<subseteq>fst(q) \<and> snd(p)\<subseteq>snd(q)"

definition diagonal_at :: "[i,i,i]\<Rightarrow>o" where
  "diagonal_at(p,n,x) \<equiv> \<langle>n,x\<rangle>\<in>fst(p) \<and> \<langle>n,x\<rangle>\<in>snd(p)"

definition diagonal_request :: "[i,i]\<Rightarrow>i" where
  "diagonal_request(P,x) \<equiv> {p\<in>P. \<exists>n\<in>nat. diagonal_at(p,n,x)}"

definition boxes_linked :: "[i,i]\<Rightarrow>o" where
  "boxes_linked(P,G) \<equiv> G\<subseteq>P \<and> (\<forall>p\<in>G. \<forall>q\<in>G. \<exists>t\<in>P. extends_box(t,p) \<and> extends_box(t,q))"

lemma empty_rows: "0\<in>rows(X,R)" by (simp add: rows_def)

lemma row_support:
  assumes h: "p\<in>rows(X,R)"
  shows "Finite(domain(p))"
proof -
  have f: "p\<in>Fin(nat\<times>X)" using h unfolding rows_def by blast
  have "domain(p)\<subseteq>{fst(u). u\<in>p}" by (auto, rule_tac x="\<langle>x,y\<rangle>" in bexI, simp_all)
  then show ?thesis by (rule subset_Finite[OF _ Finite_RepFun[OF Fin_into_Finite[OF f]]])
qed

lemma row_edge:
  assumes h: "p\<in>rows(X,R)" and i: "n\<in>nat" and x: "x\<in>X" "\<langle>n,x\<rangle>\<in>p"
    and y: "y\<in>X" "\<langle>n,y\<rangle>\<in>p" and k: "x\<noteq>y"
  shows "\<langle>x,y\<rangle>\<in>R"
proof -
  have a: "\<forall>n\<in>nat. \<forall>x\<in>X. \<forall>y\<in>X. \<langle>n,x\<rangle>\<in>p \<longrightarrow> \<langle>n,y\<rangle>\<in>p \<longrightarrow> x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R"
    using h unfolding rows_def by blast
  show ?thesis by (rule mp[OF mp[OF mp[OF bspec[OF bspec[OF bspec[OF a i] x(1)] y(1)] x(2)] y(2)] k])
qed

lemma row_append:
  assumes h: "p\<in>rows(X,R)" and k: "i\<in>nat" and v: "w\<in>X" and d: "i\<notin>domain(p)"
  shows "cons(\<langle>i,w\<rangle>,p)\<in>rows(X,R)"
proof -
  have f: "p\<in>Fin(nat\<times>X)" using h unfolding rows_def by blast
  have b: "\<langle>i,w\<rangle>\<in>nat\<times>X" using k v by simp
  show ?thesis
  proof (unfold rows_def, rule CollectI[OF Fin.consI[OF b f]], intro ballI impI)
    fix n x y assume n: "n\<in>nat" and x: "x\<in>X" and y: "y\<in>X"
      and a: "\<langle>n,x\<rangle>\<in>cons(\<langle>i,w\<rangle>,p)" and z: "\<langle>n,y\<rangle>\<in>cons(\<langle>i,w\<rangle>,p)" and r: "x\<noteq>y"
    have e: "\<And>u. \<langle>i,u\<rangle>\<notin>p" using d by blast
    have l: "n\<noteq>i" using e a z r by auto
    have t: "\<langle>n,x\<rangle>\<in>p" and u: "\<langle>n,y\<rangle>\<in>p" using a z l by auto
    show "\<langle>x,y\<rangle>\<in>R" by (rule row_edge[OF h n x t y u r])
  qed
qed

lemma diagonal_persists:
  assumes a: "extends_box(q,p)" and b: "diagonal_at(p,n,x)"
  shows "diagonal_at(q,n,x)"
  using a b unfolding diagonal_at_def extends_box_def by blast

lemma first_row:
  assumes h: "p\<in>rows(X,R)\<times>rows(X,S)"
  shows "fst(p)\<in>rows(X,R)"
  using h by auto

lemma second_row:
  assumes h: "p\<in>rows(X,R)\<times>rows(X,S)"
  shows "snd(p)\<in>rows(X,S)"
  using h by auto

theorem dense_diagonal:
  assumes a: "p\<in>rows(X,R)\<times>rows(X,S)" and x: "x\<in>X"
  shows "\<exists>q\<in>diagonal_request(rows(X,R)\<times>rows(X,S),x). extends_box(q,p)"
proof -
  have b: "Finite(domain(fst(p))\<union>domain(snd(p)))"
    by (rule Finite_Un[OF row_support[OF first_row[OF a]] row_support[OF second_row[OF a]]])
  have h: "\<not>nat\<subseteq>domain(fst(p))\<union>domain(snd(p))" by (intro notI, rule notE[OF nat_not_Finite], erule subset_Finite[OF _ b])
  obtain i where i: "i\<in>nat" "i\<notin>domain(fst(p))" "i\<notin>domain(snd(p))" using h by blast
  let ?q = "\<langle>cons(\<langle>i,x\<rangle>,fst(p)),cons(\<langle>i,x\<rangle>,snd(p))\<rangle>"
  have v: "?q\<in>rows(X,R)\<times>rows(X,S)"
    by (rule SigmaI, rule row_append[OF first_row[OF a] i(1) x i(2)], rule row_append[OF second_row[OF a] i(1) x i(3)])
  have g: "?q\<in>diagonal_request(rows(X,R)\<times>rows(X,S),x)"
    by (unfold diagonal_request_def, rule CollectI[OF v], rule bexI[OF _ i(1)], simp add: diagonal_at_def)
  show ?thesis by (rule bexI[OF _ g], unfold extends_box_def, auto)
qed

theorem diagonal_unique:
  assumes d: "R\<inter>S=0" and h: "p\<in>rows(X,R)\<times>rows(X,S)" and i: "n\<in>nat"
    and x: "x\<in>X" "diagonal_at(p,n,x)" and y: "y\<in>X" "diagonal_at(p,n,y)"
  shows "x=y"
proof (rule ccontr)
  assume k: "x\<noteq>y"
  have r: "\<langle>x,y\<rangle>\<in>R" by (rule row_edge[OF first_row[OF h] i x(1) _ y(1) _ k],
    use x(2) y(2) in \<open>unfold diagonal_at_def, blast+\<close>)
  have s: "\<langle>x,y\<rangle>\<in>S" by (rule row_edge[OF second_row[OF h] i x(1) _ y(1) _ k],
    use x(2) y(2) in \<open>unfold diagonal_at_def, blast+\<close>)
  show False using not_emptyI[OF IntI[OF r s]] d by blast
qed

theorem diagonal_collapse:
  assumes d: "R\<inter>S=0" and l: "boxes_linked(rows(X,R)\<times>rows(X,S),G)"
    and m: "\<And>x. x\<in>X \<Longrightarrow> G\<inter>diagonal_request(rows(X,R)\<times>rows(X,S),x)\<noteq>0"
  shows "X \<lesssim> nat"
proof (rule numbered_by[where C="\<lambda>x n. \<exists>p\<in>G. diagonal_at(p,n,x)"])
  fix x assume x: "x\<in>X"
  show "\<exists>n\<in>nat. \<exists>p\<in>G. diagonal_at(p,n,x)" using m[OF x] unfolding diagonal_request_def by blast
next
  fix x y n assume x: "x\<in>X" and y: "y\<in>X" and n: "n\<in>nat"
    and r: "\<exists>p\<in>G. diagonal_at(p,n,x)" and s: "\<exists>q\<in>G. diagonal_at(q,n,y)"
  obtain p where p: "p\<in>G" "diagonal_at(p,n,x)" using r by blast
  obtain q where q: "q\<in>G" "diagonal_at(q,n,y)" using s by blast
  obtain t where t: "t\<in>rows(X,R)\<times>rows(X,S)" "extends_box(t,p)" "extends_box(t,q)"
    using bspec[OF bspec[OF conjunct2[OF l[unfolded boxes_linked_def]] p(1)] q(1)] by blast
  show "x=y" by (rule diagonal_unique[OF d t(1) n x diagonal_persists[OF t(2) p(2)] y diagonal_persists[OF t(3) q(2)]])
qed

lemma countable_image:
  assumes z: "X \<lesssim> nat" and g: "h\<in>surj(X,A)"
  shows "A \<lesssim> nat"
proof -
  obtain f where f: "f\<in>inj(X,nat)" using z unfolding lepoll_def by blast
  let ?Q = "\<lambda>a n. \<exists>x\<in>X. h`x=a \<and> f`x=n"
  show ?thesis
  proof (rule numbered_by[where C="?Q"])
    fix a assume a: "a\<in>A"
    obtain x where x: "x\<in>X" "h`x=a" using g[unfolded surj_def] a by blast
    show "\<exists>n\<in>nat. ?Q(a,n)" by (rule bexI[OF _ apply_type[OF inj_is_fun[OF f] x(1)]], use x in blast)
  next
    fix a b n assume "a\<in>A" "b\<in>A" "n\<in>nat" and p: "?Q(a,n)" and q: "?Q(b,n)"
    obtain x where x: "x\<in>X" "h`x=a" "f`x=n" using p by blast
    obtain y where y: "y\<in>X" "h`y=b" "f`y=n" using q by blast
    have "x=y" by (rule inj_apply_equality[OF f trans[OF x(3) sym[OF y(3)]] x(1) y(1)])
    then show "a=b" using x(2) y(2) by simp
  qed
qed

text \<open>A is a fixed set in the extension, in the application the old
  reals. No assertion is made about all reals in the extension.\<close>

theorem old_codes:
  assumes d: "R\<inter>S=0" and l: "boxes_linked(rows(X,R)\<times>rows(X,S),G)"
    and m: "\<And>x. x\<in>X \<Longrightarrow> G\<inter>diagonal_request(rows(X,R)\<times>rows(X,S),x)\<noteq>0"
    and g: "h\<in>surj(X,A)"
  shows "A \<lesssim> nat"
  by (rule countable_image[OF diagonal_collapse[OF d l m] g])

end
