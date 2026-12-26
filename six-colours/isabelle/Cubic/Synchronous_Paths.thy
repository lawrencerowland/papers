theory Synchronous_Paths
  imports Prefix_Bound
begin

section \<open>Several walks with separate transition rules\<close>

definition component :: "'i \<Rightarrow> ('i \<Rightarrow> 'l) list \<Rightarrow> 'l list" where
  "component i w = map (\<lambda>a. a i) w"

lemma component_simps [simp]:
  "component i [] = []"
  "component i (a#w) = a i # component i w"
  "component i (take n w) = take n (component i w)"
  "length (component i w) = length w"
  by (simp_all add: component_def take_map)

definition together :: "('i \<Rightarrow> 's \<Rightarrow> 'l \<Rightarrow> 's) \<Rightarrow> ('i \<Rightarrow> 's) \<Rightarrow> ('i \<Rightarrow> 'l) \<Rightarrow> 'i \<Rightarrow> 's" where
  "together T x a i = T i (x i) (a i)"

definition productK :: "('i::finite \<Rightarrow> 's \<Rightarrow> 'l \<Rightarrow> real) \<Rightarrow> ('i \<Rightarrow> 's) \<Rightarrow> ('i \<Rightarrow> 'l) \<Rightarrow> real" where
  "productK K x a = (\<Prod>i\<in>UNIV. K i (x i) (a i))"

lemma productK_nn: "(\<And>i s a. 0 \<le> K i s a) \<Longrightarrow> 0 \<le> productK K x a"
  unfolding productK_def by (rule prod_nonneg) simp

lemma productK_one:
  fixes K :: "'i::finite \<Rightarrow> 's \<Rightarrow> 'l::finite \<Rightarrow> real"
  assumes total: "\<And>i s. (\<Sum>a\<in>UNIV. K i s a) = 1"
  shows "(\<Sum>a\<in>UNIV. productK K x a) = 1"
  unfolding productK_def using independent_product_sum[of "\<lambda>i. K i (x i)"]
  by (simp add: total)

lemma product_path:
  "weight (together T) (productK K) x w =
    (\<Prod>i\<in>UNIV. weight (T i) (K i) (x i) (component i w))"
  by (induction w arbitrary: x) (simp_all add: productK_def together_def prod.distrib)

lemma marginal_path:
  fixes K :: "'i::finite \<Rightarrow> 's \<Rightarrow> 'l::finite \<Rightarrow> real"
  assumes total: "\<And>i s. (\<Sum>a\<in>UNIV. K i s a) = 1"
  shows "walkE (together T) (productK K) x n (\<lambda>w. F (component i w)) = walkE (T i) (K i) (x i) n F"
proof (induction n arbitrary: x F)
  case 0 then show ?case by simp
next
  case (Suc n)
  let ?f = "\<lambda>b. walkE (T i) (K i) (T i (x i) b) n (\<lambda>w. F (b#w))"
  have law: "(\<Sum>a\<in>UNIV. productK K x a * ?f (a i)) = (\<Sum>b\<in>UNIV. K i (x i) b * ?f b)"
    unfolding productK_def
    by (rule independent_product_marginal[of "\<lambda>j. K j (x j)" ?f i]) (simp add: total)
  have a: "walkE (together T) (productK K) (together T x l) n (\<lambda>w. F (l i # component i w)) = ?f (l i)" for l
    by (subst Suc.IH[where F="\<lambda>v. F (l i#v)"]) (simp add: together_def)
  show ?case by (simp only: walkE_Suc component_simps a law)
qed

definition iidW :: "('l \<Rightarrow> real) \<Rightarrow> 'l list \<Rightarrow> real" where
  "iidW q w = prod_list (map q w)"

lemma iidW_simps [simp]:
  "iidW q [] = 1"
  "iidW q (a#w) = q a * iidW q w"
  "iidW q (u@v) = iidW q u * iidW q v"
  by (simp_all add: iidW_def prod_list.append)

lemma constant_path: "weight T (\<lambda>_. q) x w = iidW q w"
  by (induction w arbitrary: x) simp_all

definition independent :: "('l \<Rightarrow> real) \<Rightarrow> ('i::finite \<Rightarrow> 'l) \<Rightarrow> real" where
  "independent q a = (\<Prod>i\<in>UNIV. q (a i))"

lemma iid_joint: "iidW (independent q) w = (\<Prod>i\<in>UNIV. iidW q (component i w))"
  by (induction w) (simp_all add: independent_def prod.distrib)

lemma iid_nn: "(\<And>l. 0\<le>q l) \<Longrightarrow> 0\<le>iidW q w"
  by (induction w) (simp_all add: mult_nonneg_nonneg)

lemma marginal_iid:
  fixes q :: "'l::finite \<Rightarrow> real" and i :: "'i::finite"
  assumes q: "(\<Sum>a\<in>UNIV. q a) = 1"
  shows "(\<Sum>w\<in>wordsN n. iidW (independent q) w * F (component i w)) = (\<Sum>v\<in>wordsN n. iidW q v * F v)"
proof -
  let ?K = "\<lambda>(_::'i) (_::unit). q"
  let ?T = "\<lambda>(_::'i) (_::unit) (_::'l). ()"
  have "productK ?K = (\<lambda>_. independent q)" by (simp add: fun_eq_iff productK_def independent_def)
  then show ?thesis
    using marginal_path[where K= ?K and T= ?T and x="\<lambda>_. ()" and i=i and F=F and n=n, OF q]
    by (simp add: walkE_def constant_path)
qed

end
