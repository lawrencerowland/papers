theory ZF_Omitted
  imports ZF_Label_Order
begin

section \<open>Omitted intervals and decision antichains\<close>

locale omitted =
  fixes Q r I and Orb :: "i\<Rightarrow>i" and value :: "[i,i]\<Rightarrow>i" and base :: "i\<Rightarrow>i"
    and decides :: "[i,i]\<Rightarrow>o"
  assumes idx: "I\<subseteq>nat" and high: "\<And>n. n\<in>nat \<Longrightarrow> \<exists>j\<in>I. n\<in>j"
    and row: "\<And>j. j\<in>I \<Longrightarrow> Orb(j)\<subseteq>Q" and non: "\<And>j. j\<in>I \<Longrightarrow> Orb(j)\<noteq>0"
    and read: "\<And>j p n. j\<in>I \<Longrightarrow> p\<in>Orb(j) \<Longrightarrow> n\<in>succ(j) \<Longrightarrow> decides(p,n)"
    and coherent: "\<And>p q n. p\<in>Q \<Longrightarrow> q\<in>Q \<Longrightarrow> decides(p,n) \<Longrightarrow> decides(q,n) \<Longrightarrow>
                    \<not>opposite(Q,r,p,q) \<Longrightarrow> value(p,n)=value(q,n)"
    and single: "\<And>j p q. j\<in>I \<Longrightarrow> p\<in>Orb(j) \<Longrightarrow> q\<in>Orb(j) \<Longrightarrow>
                (\<forall>n\<in>succ(j). value(p,n)=value(q,n)) \<Longrightarrow> p=q"
    and changed: "\<And>j p. j\<in>I \<Longrightarrow> p\<in>Orb(j) \<Longrightarrow> value(p,j)\<noteq>base(j)"
    and steady: "\<And>j k p. j\<in>I \<Longrightarrow> k\<in>I \<Longrightarrow> j\<in>k \<Longrightarrow> p\<in>Orb(k) \<Longrightarrow> value(p,j)=base(j)"
begin

abbreviation total where "total \<equiv> (\<Union>j\<in>I. Orb(j))"

lemma same_answers:
  assumes j: "j\<in>I" and k: "k\<in>I" and p: "p\<in>Orb(j)" and q: "q\<in>Orb(k)"
    and comp: "\<not>opposite(Q,r,p,q)" and a: "n\<in>succ(j)" and b: "n\<in>succ(k)"
  shows "value(p,n)=value(q,n)"
  by (rule coherent[OF subsetD[OF row[OF j] p] subsetD[OF row[OF k] q] read[OF j p a] read[OF k q b] comp])

lemma orbit_disjoint:
  assumes j: "j\<in>I" and k: "k\<in>I" and p: "p\<in>Orb(j)" and q: "q\<in>Orb(k)" and neq: "p\<noteq>q"
  shows "opposite(Q,r,p,q)"
proof (rule ccontr)
  assume comp: "\<not>opposite(Q,r,p,q)"
  have tr: "j\<in>k \<or> j=k \<or> k\<in>j"
    by (rule Ord_linear[OF nat_into_Ord[OF subsetD[OF idx j]] nat_into_Ord[OF subsetD[OF idx k]]])
  consider (left) "j\<in>k" | (same) "j=k" | (right) "k\<in>j" using tr by blast
  then show False
  proof cases
    case left
    have eq: "value(p,j)=value(q,j)" by (rule same_answers[OF j k p q comp]) (use left in auto)
    show False using eq changed[OF j p] steady[OF j k left q] by simp
  next
    case same
    have qj: "q\<in>Orb(j)" using same q by simp
    have "p=q" by (rule single[OF j p qj], intro ballI, rule same_answers[OF j j p qj comp]) assumption+
    then show False using neq by simp
  next
    case right
    have eq: "value(p,k)=value(q,k)" by (rule same_answers[OF j k p q comp]) (use right in auto)
    show False using eq changed[OF k q] steady[OF k j right p] by simp
  qed
qed

theorem no_ccc:
  assumes supports: "\<And>f. f\<in>total -> nat \<Longrightarrow> \<exists>n\<in>nat. \<forall>j\<in>I. n\<in>j \<longrightarrow>
        (\<forall>p\<in>Orb(j). \<exists>q\<in>Orb(j). f`p=f`q \<and> value(p,n)\<noteq>value(q,n))"
  shows "\<not>countable_chain_condition(Q,r)"
proof
  assume cc: "countable_chain_condition(Q,r)"
  have sub: "total \<subseteq> Q" using row by blast
  have chain: "\<forall>p\<in>total. \<forall>q\<in>total. p\<noteq>q \<longrightarrow> opposite(Q,r,p,q)"
    by (intro ballI impI, elim UN_E, rule orbit_disjoint) assumption+
  have "total \<lesssim> nat" using cc sub chain unfolding countable_chain_condition_def by blast
  then obtain f where f: "f\<in>inj(total,nat)" unfolding lepoll_def by blast
  obtain n where n: "n\<in>nat" and good: "\<forall>j\<in>I. n\<in>j \<longrightarrow>
        (\<forall>p\<in>Orb(j). \<exists>q\<in>Orb(j). f`p=f`q \<and> value(p,n)\<noteq>value(q,n))"
    using supports[OF inj_is_fun[OF f]] by (rule bexE)
  obtain j where j: "j\<in>I" "n\<in>j" using high[OF n] by (rule bexE)
  obtain p where p: "p\<in>Orb(j)" using non[OF j(1)] by blast
  obtain q where q: "q\<in>Orb(j)" "f`p=f`q \<and> value(p,n)\<noteq>value(q,n)"
    using bspec[OF mp[OF bspec[OF good j(1)] j(2)] p] by (rule bexE)
  have "p=q" by (rule inj_apply_equality[OF f conjunct1[OF q(2)] UN_I[where B=Orb, OF j(1) p] UN_I[where B=Orb, OF j(1) q(1)]])
  then show False using q(2) by simp
qed

end

end
