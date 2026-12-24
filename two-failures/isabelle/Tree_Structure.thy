section \<open>A rooted tree and its legal finite records\<close>
theory Tree_Structure imports Colour_Graphs
begin

definition rooted :: "[i,i,i\<Rightarrow>i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "rooted(T,r,d,J) \<equiv> r\<in>T \<and> d(r)=0 \<and> (\<forall>x\<in>T. d(x)\<in>nat) \<and>
    (\<forall>x\<in>T. \<forall>y. J(x,y) \<longrightarrow> (y\<in>T \<and> y\<noteq>r \<and> d(y)=succ(d(x)))) \<and>
    (\<forall>x\<in>T. \<forall>y\<in>T. \<forall>z. J(x,z) \<and> J(y,z) \<longrightarrow> x=y) \<and>
    (\<forall>y\<in>T. y\<noteq>r \<longrightarrow> (\<exists>x\<in>T. J(x,y)))"

definition fresh_pair :: "[i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "fresh_pair(T,J) \<equiv> \<forall>x\<in>T. \<forall>A\<in>Fin(T). \<exists>y\<in>T. \<exists>z\<in>T.
    J(x,y) \<and> J(x,z) \<and> y\<noteq>z \<and> y\<notin>A \<and> z\<notin>A"

definition ancestors :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "ancestors(T,A,J) \<equiv> \<forall>x\<in>T. \<forall>y\<in>A. J(x,y) \<longrightarrow> x\<in>A"

definition fork_at :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "fork_at(p,x,J) \<equiv> (\<exists>y. J(x,y) \<and> \<langle>y,0\<rangle>\<in>p) \<and> (\<exists>z. J(x,z) \<and> \<langle>z,1\<rangle>\<in>p)"

definition ready :: "[i,i,i,i,i\<Rightarrow>i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "ready(T,r,p,n,d,J) \<equiv> p\<in>palettes(T,r) \<and> ancestors(T,seen(r,p),J) \<and>
    (\<forall>x\<in>seen(r,p). d(x)\<in>n \<longrightarrow> fork_at(p,x,J))"

definition records :: "[i,i,i\<Rightarrow>i,[i,i]\<Rightarrow>o]\<Rightarrow>i" where
  "records(T,r,d,J) \<equiv> {p\<in>palettes(T,r). \<exists>n\<in>nat.
     ready(T,r,p,n,d,J) \<and> (\<forall>x\<in>seen(r,p). d(x)\<subseteq>n)}"

definition tall :: "[i,i,i,i\<Rightarrow>i]\<Rightarrow>o" where
  "tall(r,p,n,d) \<equiv> \<exists>x\<in>seen(r,p). n\<subseteq>d(x)"

lemma branch_data:
  assumes a: "rooted(T,r,d,J)" and x: "x\<in>T" and b: "J(x,y)"
  shows "y\<in>T \<and> y\<noteq>r \<and> d(y)=succ(d(x))"
  using a x b unfolding rooted_def by blast

lemma fork_mono:
  assumes s: "p\<subseteq>q" and h: "fork_at(p,x,J)"
  shows "fork_at(q,x,J)"
  using s h unfolding fork_at_def by blast

lemma root_record:
  assumes a: "rooted(T,r,d,J)"
  shows "0\<in>records(T,r,d,J)"
  by (unfold records_def, rule CollectI[OF empty_palette], rule bexI[where x=0],
    use a empty_palette[where T=T and r=r] in \<open>auto simp: ready_def ancestors_def seen_def rooted_def\<close>)

lemma record_palette:
  "p\<in>records(T,r,d,J) \<Longrightarrow> p\<in>palettes(T,r)"
  unfolding records_def by blast

lemma record_closed:
  "p\<in>records(T,r,d,J) \<Longrightarrow> ancestors(T,seen(r,p),J)"
  unfolding records_def ready_def by blast

lemma root_finite_path:
  assumes t: "rooted(T,r,d,J)" and x: "x\<in>T"
  shows "\<exists>A\<in>Fin(T). x\<in>A \<and> ancestors(T,A,J)"
proof -
  have f: "\<And>n. n\<in>nat \<Longrightarrow> \<forall>v\<in>T. d(v)=n \<longrightarrow> (\<exists>A\<in>Fin(T). v\<in>A \<and> ancestors(T,A,J))"
  proof -
    fix n assume nn: "n\<in>nat"
    show "\<forall>v\<in>T. d(v)=n \<longrightarrow> (\<exists>A\<in>Fin(T). v\<in>A \<and> ancestors(T,A,J))"
    using nn
    proof (induct n)
      case 0
      show ?case
      proof (intro ballI impI)
        fix v assume v: "v\<in>T" "d(v)=0"
        have r: "v=r"
        proof (rule ccontr)
          assume "v\<noteq>r"
          then obtain w where w: "w\<in>T" "J(w,v)" using t v(1) unfolding rooted_def by blast
          show False using branch_data[OF t w] v(2) by simp
        qed
        have b: "{v}\<in>Fin(T)" by (simp add: v(1))
        show "\<exists>A\<in>Fin(T). v\<in>A \<and> ancestors(T,A,J)"
          by (rule bexI[OF _ b], use r t in \<open>auto simp: rooted_def ancestors_def\<close>)
      qed
    next
      case (succ n)
      show ?case
      proof (intro ballI impI)
        fix v assume v: "v\<in>T" "d(v)=succ(n)"
        have "v\<noteq>r" using v(2) t unfolding rooted_def by auto
        then obtain w where w: "w\<in>T" "J(w,v)" using t v(1) unfolding rooted_def by blast
        have k: "d(w)=n" using v(2) branch_data[OF t w] by simp
        obtain A where a: "A\<in>Fin(T)" "w\<in>A" "ancestors(T,A,J)" using succ.hyps(2) w(1) k by blast
        have u: "\<And>i. \<lbrakk>i\<in>T; J(i,v)\<rbrakk> \<Longrightarrow> i=w" using t w unfolding rooted_def by blast
        show "\<exists>A\<in>Fin(T). v\<in>A \<and> ancestors(T,A,J)"
          by (rule bexI[OF _ Fin.consI[OF v(1) a(1)]], use a u in \<open>auto simp: ancestors_def\<close>)
      qed
    qed
  qed
  have "d(x)\<in>nat" using x t unfolding rooted_def by blast
  then show ?thesis using x f by blast
qed

end
