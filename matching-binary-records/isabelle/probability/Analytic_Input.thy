theory Analytic_Input
  imports "HOL-Analysis.Analysis" "Weyl_Transport.Random_Inputs"
begin

section \<open>From analytic strict sublevels to the simultaneous prefix tests\<close>

type_synonym comparison = "vertex \<times> vertex \<times> (nat \<Rightarrow> nat)"

definition analytic_input :: "(vertex \<Rightarrow> vertex \<Rightarrow> real) \<Rightarrow> bool" where
  "analytic_input d \<longleftrightarrow> (\<forall>t>0. \<exists>C::comparison set. closed C \<and>
      (\<forall>x y. d x y < t \<longleftrightarrow> (\<exists>b. (x,y,b) \<in> C)))"

lemma prefix_convergence:
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> 'a::topological_space"
  assumes eq: "\<And>n. front n (f n) = front n x"
  shows "(f \<longlongrightarrow> x) sequentially"
proof -
  have coordinate: "((\<lambda>n. f n i) \<longlongrightarrow> x i) sequentially" for i
  proof (rule tendsto_eventually)
    have hit: "f n i = x i" if "i<n" for n
      using fun_cong[OF eq[of n], of i] that by (simp add: front_def)
    show "eventually (\<lambda>n. f n i = x i) sequentially"
      using eventually_gt_at_top[of i] by eventually_elim (rule hit)
  qed
  have "limitin (product_topology (\<lambda>i. euclidean) UNIV) f x sequentially"
    by (subst limitin_componentwise, simp add: euclidean_product_topology coordinate)
  then show ?thesis by (simp add: euclidean_product_topology)
qed
definition gates_of :: "(nat \<Rightarrow> nat \<Rightarrow> comparison set) \<Rightarrow> gates" where
  "gates_of C n j k u v w \<longleftrightarrow>
     (\<exists>(x,y,b)\<in>C n j. front k x=u \<and> front k y=v \<and> front k b=w)"

lemma accepts_iff:
  assumes cl: "closed (C n j)"
  shows "accepts (gates_of C) n j x y b \<longleftrightarrow> (x,y,b) \<in> C n j"
proof
  assume a: "accepts (gates_of C) n j x y b"
  have "\<forall>k. \<exists>p. p\<in>C n j \<and> front k (fst p)=front k x \<and>
                front k (fst (snd p))=front k y \<and> front k (snd (snd p))=front k b"
    using a unfolding accepts_def gates_of_def by (simp only: split_beta Bex_def) blast
  then obtain f where f: "\<And>k. f k\<in>C n j \<and> front k (fst (f k))=front k x \<and>
                front k (fst (snd (f k)))=front k y \<and> front k (snd (snd (f k)))=front k b"
    using choice by metis
  have l: "((\<lambda>k. (fst (f k),fst (snd (f k)),snd (snd (f k)))) \<longlongrightarrow> (x,y,b)) sequentially"
    by (intro tendsto_Pair prefix_convergence) (use f in auto)
  have mem: "\<And>k. f k \<in> C n j" using f by blast
  show "(x,y,b)\<in>C n j" by (rule closed_sequentially[OF cl mem]) (use l in simp)
next
  assume good: "(x,y,b)\<in>C n j"
  show "accepts (gates_of C) n j x y b"
    unfolding accepts_def gates_of_def by (intro allI, rule bexI[OF _ good]) simp
qed

theorem simultaneous_trees:
  assumes a: "analytic_input d"
  shows "\<exists>A. sublevel_trees d A"
proof -
  let ?p = "\<lambda>t (C::comparison set). closed C \<and> (\<forall>x y. d x y < t \<longleftrightarrow> (\<exists>b. (x,y,b)\<in>C))"
  define R where "R = (\<lambda>t. SOME C. ?p t C)"
  have choose: "?p t (R t)" if "0<t" for t
    unfolding R_def by (rule someI_ex) (use a that in \<open>auto simp: analytic_input_def\<close>)
  let ?q = "\<lambda>n j. dyad n j + 2*(1/2)^n"
  have pos: "0 < ?q n j" for n j
    unfolding dyad_def by (intro add_nonneg_pos) auto
  let ?C = "\<lambda>n j. R (?q n j)"
  have cl: "closed (?C n j)" for n j using choose[OF pos] by blast
  show ?thesis
  proof (rule exI[of _ "gates_of ?C"], unfold sublevel_trees_def, intro allI)
    fix n j x y
    show "(d x y < ?q n j) = (\<exists>b. accepts (gates_of ?C) n j x y b)"
      using choose[OF pos[where j=j and n=n]] by (simp only: accepts_iff[OF cl])
  qed
qed
end

