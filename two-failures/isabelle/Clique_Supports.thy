section \<open>Supports on which all cliques are finite\<close>
theory Clique_Supports imports More_Vertices
begin

definition all_edges :: "[i,i]\<Rightarrow>o" where
  "all_edges(R,A) \<equiv> \<forall>x\<in>A. \<forall>y\<in>A. x\<noteq>y \<longrightarrow> \<langle>x,y\<rangle>\<in>R"

definition ends_locally :: "[i,i]\<Rightarrow>o" where
  "ends_locally(R,E) \<equiv> \<forall>A\<in>Pow(E). all_edges(R,A) \<longrightarrow> Finite(A)"

definition no_cross :: "[i,i,i]\<Rightarrow>o" where
  "no_cross(R,A,B) \<equiv> \<forall>x\<in>A. \<forall>y\<in>B. x\<noteq>y \<and> \<langle>x,y\<rangle>\<notin>R"

text \<open>E is the old support. Off E there are no edges between the
  relocated pieces. No bound on the number of pieces is used here.\<close>

lemma edges_part: "\<lbrakk>all_edges(R,A); B\<subseteq>A\<rbrakk> \<Longrightarrow> all_edges(R,B)"
  unfolding all_edges_def by blast

theorem joint_clique_support:
  assumes e: "ends_locally(R,E)" and h: "\<And>F. F\<in>S \<Longrightarrow> ends_locally(R,F)"
    and d: "\<And>F G. \<lbrakk>F\<in>S; G\<in>S; F\<noteq>G\<rbrakk> \<Longrightarrow> no_cross(R,F-E,G-E)"
  shows "ends_locally(R,\<Union>S)"
proof (unfold ends_locally_def, intro ballI impI)
  fix A assume a: "A\<in>Pow(\<Union>S)" and b: "all_edges(R,A)"
  show "Finite(A)"
  proof (cases "A\<subseteq>E")
    case True
    show ?thesis by (rule mp[OF bspec[OF e[unfolded ends_locally_def] PowI[OF True]] b])
  next
    case False
    obtain x F where x: "x\<in>A" "x\<in>F-E" and f: "F\<in>S" using a False by blast
    have s: "A\<subseteq>E\<union>F"
    proof
      fix y assume y: "y\<in>A"
      obtain G where g: "G\<in>S" "y\<in>G" using a y by blast
      show "y\<in>E\<union>F"
      proof (rule ccontr)
        assume u: "y\<notin>E\<union>F"
        have ne: "F\<noteq>G" using g u by blast
        have z: "y\<in>G-E" using u g by blast
        have k: "x\<noteq>y \<and> \<langle>x,y\<rangle>\<notin>R" by (rule bspec[OF bspec[OF d[OF f g(1) ne, unfolded no_cross_def] x(2)] z])
        show False using b x(1) y k unfolding all_edges_def by blast
      qed
    qed
    have v: "Finite(A\<inter>E)"
      by (rule mp[OF bspec[OF e[unfolded ends_locally_def] PowI[OF Int_lower2]] edges_part[OF b Int_lower1]])
    have w: "Finite(A\<inter>F)"
      by (rule mp[OF bspec[OF h[OF f, unfolded ends_locally_def] PowI[OF Int_lower2]] edges_part[OF b Int_lower1]])
    have l: "A\<subseteq>(A\<inter>E)\<union>(A\<inter>F)" using s by blast
    show ?thesis by (rule subset_Finite[OF l Finite_Un[OF v w]])
  qed
qed

definition exterior_twins :: "[i,i]\<Rightarrow>o" where
  "exterior_twins(X,R) \<equiv> \<forall>A\<in>Pow(X). \<exists>E\<in>Pow(X). ends_locally(R,E) \<and>
    (\<forall>x\<in>A-E. \<exists>y\<in>A. x\<noteq>y \<and> \<langle>x,y\<rangle>\<notin>R)"

theorem no_infinite_clique:
  assumes h: "exterior_twins(X,R)"
  shows "ends_locally(R,X)"
proof (unfold ends_locally_def, intro ballI impI)
  fix A assume a: "A\<in>Pow(X)" and b: "all_edges(R,A)"
  obtain E where e: "ends_locally(R,E)" and d: "\<forall>x\<in>A-E. \<exists>y\<in>A. x\<noteq>y \<and> \<langle>x,y\<rangle>\<notin>R"
    using bspec[OF h[unfolded exterior_twins_def] a] by blast
  have l: "A\<subseteq>E" using b d unfolding all_edges_def by blast
  show "Finite(A)" by (rule mp[OF bspec[OF e[unfolded ends_locally_def] PowI[OF l]] b])
qed

end
