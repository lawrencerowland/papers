section \<open>A dense suborder and its countably many requests\<close>
theory Tree_Demands imports Arbitrary_Height
begin

lemma demand_from_palette:
  assumes t: "rooted(T,r,d,J)" and s: "fresh_pair(T,J)" and n: "n\<in>nat"
    and p: "p\<in>palettes(T,r)"
  shows "\<exists>q\<in>records(T,r,d,J). p\<subseteq>q \<and> tall(r,q,n,d)"
proof -
  obtain u where u: "u\<in>palettes(T,r)" "p\<subseteq>u" "ancestors(T,seen(r,u),J)" using close_colouring[OF t p] by blast
  have c: "u\<subseteq>tokens(T,r)" using graphD[OF u(1)] by simp
  obtain q where q: "q\<in>records(T,r,d,J)" "u\<subseteq>q" "tall(r,q,n,d)"
    using finish_colouring[OF t freely_supply[OF t s] n u(1,3) c] by blast
  show ?thesis by (rule bexI[OF _ q(1)], rule conjI[OF subset_trans[OF u(2) q(2)] q(3)])
qed

theorem dense_records:
  assumes t: "rooted(T,r,d,J)" and s: "fresh_pair(T,J)" and p: "p\<in>palettes(T,r)"
  shows "\<exists>q\<in>records(T,r,d,J). p\<subseteq>q"
  using demand_from_palette[OF t s nat_0I p] by blast

lemma height_open:
  assumes h: "tall(r,p,n,d)" and u: "p\<subseteq>q"
  shows "tall(r,q,n,d)"
  using h seen_mono[OF u, of r] unfolding tall_def by blast

lemma higher_forks:
  assumes p: "p\<in>records(T,r,d,J)" and z: "tall(r,p,succ(d(x)),d)"
    and x: "x\<in>seen(r,p)"
  shows "fork_at(p,x,J)"
proof -
  obtain k where k: "ready(T,r,p,k,d,J)" "\<forall>v\<in>seen(r,p). d(v)\<subseteq>k"
    using p unfolding records_def by blast
  obtain y where y: "y\<in>seen(r,p)" "succ(d(x))\<subseteq>d(y)" using z unfolding tall_def by blast
  have "d(x)\<in>k" using subset_trans[OF y(2) bspec[OF k(2) y(1)]] by blast
  then show ?thesis using k(1) x unfolding ready_def by blast
qed

theorem tree_thinning:
  assumes c: "indexed_choice(nat)" and t: "rooted(T,r,d,J)" and s: "fresh_pair(T,J)"
  shows "thinning(nat,records(T,r,d,J),\<lambda>p q. extends_both(records(T,r,d,J),p,q))"
proof -
  have a: "records(T,r,d,J)\<subseteq>palettes(T,r)" unfolding records_def by blast
  show ?thesis by (rule dense_thinning[OF c a dense_records[OF t s]])
qed

end
