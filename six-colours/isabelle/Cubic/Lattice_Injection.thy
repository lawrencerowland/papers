theory Lattice_Injection
  imports Height_Tags
begin

section \<open>All stations, including all replicas, receive different points\<close>

lemma plane_identifies:
  assumes l: "length u=length v" and k: "k\<le>length u" and m: "m\<le>length v"
    and eq: "\<And>b. track b u j t k + translateN c = track b v j t m + translateN d"
    and g: "grade (length u) c = grade (length v) d"
  shows "c=d \<and> u=v \<and> k=m"
proof -
  let ?b = "fixed_axis (length u) t"
  have a: "?b = fixed_axis (length v) t" by (simp only: l)
  have b1: "track ?b u j t k < height (length u)" by (rule fixed_small[OF refl])
  have b2: "track ?b v j t m < height (length u)" by (subst (2) l, rule fixed_small[OF a])
  have b3: "2^length u dvd track ?b u j t k" by (rule coarse_grid[OF refl])
  have b4: "2^length u dvd track ?b v j t m" by (subst l, rule coarse_grid[OF a])
  have c: "c=d"
    by (rule recover_copy[OF b1 b2 b3 b4 eq]) (use g in \<open>simp only: l\<close>)
  have v: "track b u j t k = track b v j t m" for b using eq[of b] c by simp
  show ?thesis using c station_injective[OF l k m v] by simp
qed

theorem locate_inj:
  assumes vx: "valid x" and vy: "valid y" and eq: "locate c x = locate d y"
  shows "c=d \<and> x=y"
proof -
  obtain u j t a k b where x: "x=((u,j,t),a,k,b)" by (cases x) auto
  obtain v r s h m f where y: "y=((v,r,s),h,m,f)" by (cases y) auto
  have ht: "t<height (length u)" "k\<le>length u" using vx by (simp_all add: x)
  have hs: "s<height (length v)" "m\<le>length v" using vy by (simp_all add: y)
  note alt = same_altitude[OF vx vy eq]
  have i: "length u=length v \<and> t=s"
    by (rule level_unique[OF ht(1) hs(1)]) (use alt in \<open>simp add: x y\<close>)
  have r: "j=r \<and> subtag a b (grade (length u) c) = subtag h f (grade (length v) d)"
    by (rule unpack[OF subtag_bound subtag_bound]) (use alt in \<open>simp add: x y\<close>)
  have q: "a=h \<and> b=f \<and> grade (length u) c = grade (length v) d"
    by (rule subtag_unique[OF conjunct2[OF r]])
  have p: "track z u j t k + translateN c = track z v j t m + translateN d" for z
    using same_plane[OF eq, of z] conjunct1[OF r] conjunct2[OF i] by (simp add: x y)
  have w: "c=d \<and> u=v \<and> k=m"
    by (rule plane_identifies[OF conjunct1[OF i] ht(2) hs(2) p]) (use q in simp)
  show ?thesis using w i q r by (simp add: x y)
qed

end
