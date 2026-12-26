theory Several_Walks
  imports Path_Comparison
begin

lemma chosen_product:
  fixes a b :: "'i::finite \<Rightarrow> real"
  assumes a: "\<And>i. 0 \<le> a i" and le: "\<And>i. a i \<le> b i" and t: "0 \<le> t"
    and h: "p * a i \<le> t * b i"
  shows "p * prod a UNIV \<le> t * prod b UNIV"
proof -
  have pos: "0 \<le> t * b i" by (intro mult_nonneg_nonneg t order_trans[OF a le])
  have small: "prod a (UNIV-{i}) \<le> prod b (UNIV-{i})"
    by (rule prod_mono) (simp add: a le)
  show ?thesis
    by (subst prod.remove[OF finite UNIV_I, where x=i], subst prod.remove[OF finite UNIV_I, where x=i],
        simp only: mult.assoc[symmetric], intro mult_mono h small pos prod_nonneg a)
qed

definition endpoint ::
  "('i \<Rightarrow> 's \<Rightarrow> 'l \<Rightarrow> 's) \<Rightarrow> 'i \<Rightarrow> ('i \<Rightarrow> 'l) list \<Rightarrow> 's \<Rightarrow> 's"
where
  "endpoint T i w s = arrival (T i) s (component i w)"

locale fleet = sample W p
  for W :: "'s set" and p +
  fixes T :: "'i::finite \<Rightarrow> 's \<Rightarrow> 'l::finite \<Rightarrow> 's" and q :: "'l \<Rightarrow> real" and rv :: "'l \<Rightarrow> 'l" and hold :: 'l
  assumes step: "\<And>i. instructions (T i) q rv hold"
begin

sublocale E: reflecting W p "T i" q rv hold for i
  by (rule reflecting.intro[OF sample_axioms step])

abbreviation joint where "joint \<equiv> productK E.kernel"
abbreviation atS where "atS s \<equiv> (\<lambda>(_::'i). s)"
abbreviation J where "J s n \<equiv> walkE (together T) joint (atS s) n"
abbreviation loss where "loss d s i w \<equiv> overrun (T i) (E.reject i) d s (component i w)"

definition safe where "safe d s w \<longleftrightarrow> (\<forall>i. loss d s i w \<le> 0)"

definition cost :: "real \<Rightarrow> real" where "cost d = exp (2*d) ^ card (UNIV::'i set)"

lemma cost_pos [simp]: "0 < cost d" by (simp add: cost_def)

lemma jnn: "0 \<le> joint x a"
  by (intro productK_nn E.kernel_nn)

lemma jone: "(\<Sum>a\<in>UNIV. joint x a) = 1"
  by (intro productK_one E.kernel_one)

lemma safe_prefix: "safe d s w \<Longrightarrow> safe d s (take n w)"
  by (auto simp: safe_def intro: order_trans[OF overrun_take])

lemma joint_cost:
  assumes good: "safe d s w"
  shows "p s * weight (together T) joint (atS s) w \<le>
      p (endpoint T i w s) * (iidW (independent q) w * cost d ^ length w)"
proof -
  let ?a = "\<lambda>j. weight (T j) (E.kernel j) s (component j w)"
  let ?b = "\<lambda>j. iidW q (component j w) * exp (2*d)^length w"
  have g: "loss d s j w \<le> 0" for j using good unfolding safe_def by blast
  have b: "?a j \<le> ?b j" for j using E.plain_cost[OF g[of j]] by simp
  have endpt: "p s * ?a i \<le> p (endpoint T i w s) * ?b i"
    using E.end_cost[OF g[of i]] by (simp add: endpoint_def)
  have "p s * prod ?a UNIV \<le> p (endpoint T i w s) * prod ?b UNIV"
    by (rule chosen_product[where i=i]) (auto intro!: weight_pos E.kernel_nn b pos endpt)
  then show ?thesis
    by (simp only: product_path iid_joint prod.distrib prod_constant cost_def power_mult[symmetric] mult.commute)
qed

end

end
