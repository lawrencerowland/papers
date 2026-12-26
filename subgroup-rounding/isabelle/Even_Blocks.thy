theory Even_Blocks
 imports Rounding Block_Sums
begin

section \<open>The subgroup needed for one family of sets\<close>

text \<open>A point x of a set C is stored with the tag C. This works for
families with overlaps. For every C the integer total on its own block
must be even. There is no demand for an ordering of C or of the basis.\<close>

definition points :: "i\<Rightarrow>i" where
  "points(L) \<equiv> (\<Sum>C\<in>L. C)"

definition even_blocks :: "i\<Rightarrow>i" where
  "even_blocks(L) \<equiv> {w\<in>wordsZ(points(L)). \<forall>C\<in>L. \<not>oddz(block_total(points(L),w,{C}\<times>C))}"

lemma tagged_point: "\<lbrakk>C\<in>L; x\<in>C\<rbrakk> \<Longrightarrow> \<langle>C,x\<rangle>\<in>points(L)"
  unfolding points_def by blast

lemma eb_member: "h\<in>even_blocks(L) \<Longrightarrow> h\<in>wordsZ(points(L))"
  unfolding even_blocks_def by (erule CollectD1)

lemma eb_total: "\<lbrakk>h\<in>even_blocks(L); C\<in>L\<rbrakk> \<Longrightarrow> \<not>oddz(block_total(points(L),h,{C}\<times>C))"
  unfolding even_blocks_def by (erule CollectE, erule bspec, assumption)

theorem even_group: "zsub(points(L),even_blocks(L))"
proof -
  let ?A="points(L)"
  let ?H="even_blocks(L)"
  have sub: "?H\<subseteq>wordsZ(?A)" by (rule subsetI, erule eb_member)
  have z: "wz(?A)\<in>?H" unfolding even_blocks_def by simp
  show ?thesis
  proof (unfold zsub_def, rule conjI[OF sub], rule conjI[OF z], intro ballI)
    fix x y assume x: "x\<in>?H" and y: "y\<in>?H"
    note a=eb_member[OF x] and b=eb_member[OF y]
    show "wp(?A,x,y)\<in>?H \<and> wm(?A,x,y)\<in>?H"
    proof (unfold even_blocks_def, intro conjI CollectI ballI wp_ok[OF a b] wm_ok[OF a b])
      fix C assume c: "C\<in>L"
      show "\<not>oddz(block_total(?A,wp(?A,x,y),{C}\<times>C))" by (simp only: bt_add_sub(1)[OF a b] oddz_plus,
        use eb_total[OF x c] eb_total[OF y c] in blast)
    next
      fix C assume c: "C\<in>L"
      show "\<not>oddz(block_total(?A,wm(?A,x,y),{C}\<times>C))" by (simp only: bt_add_sub(2)[OF a b] oddz_sub,
        use eb_total[OF x c] eb_total[OF y c] in blast)
    qed
  qed
qed

theorem even_doubles:
  assumes w: "w\<in>wordsZ(points(L))"
  shows "wd(points(L),w)\<in>even_blocks(L)"
  unfolding even_blocks_def by (rule CollectI[OF wd_ok[OF w]], simp add: bt_twice[OF w])

lemma eb_transfer:
  assumes c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C"
  shows "wm(points(L),wu(points(L),\<langle>C,x\<rangle>),wu(points(L),\<langle>C,y\<rangle>))\<in>even_blocks(L)"
proof -
  let ?A="points(L)"
  note a=tagged_point[OF c x] and b=tagged_point[OF c y]
  show ?thesis
  proof (unfold even_blocks_def, rule CollectI[OF wm_ok[OF wu_ok[OF a] wu_ok[OF b]]], rule ballI)
    fix D assume "D\<in>L"
    have e: "\<langle>C,x\<rangle>\<in>{D}\<times>D \<longleftrightarrow> \<langle>C,y\<rangle>\<in>{D}\<times>D" using x y by blast
    show "\<not>oddz(block_total(?A,wm(?A,wu(?A,\<langle>C,x\<rangle>),wu(?A,\<langle>C,y\<rangle>)),{D}\<times>D))"
      by (simp only: bt_add_sub(2)[OF wu_ok[OF a] wu_ok[OF b]] bt_unit[OF a] bt_unit[OF b] e, simp)
  qed
qed

section \<open>The finite set of answers in a block\<close>

definition local_support :: "[i,i,i]\<Rightarrow>i" where
  "local_support(L,C,w) \<equiv> {y\<in>C. \<langle>C,y\<rangle>\<in>wsupp(points(L),w)}"

lemma local_finite:
  assumes w: "w\<in>wordsZ(points(L))"
  shows "local_support(L,C,w)\<in>Fin(C)"
proof -
  have h: "Finite({snd(t). t\<in>wsupp(points(L),w)})" by (rule Finite_RepFun[OF wsfin[OF w]])
  have s: "local_support(L,C,w)\<subseteq>{snd(t). t\<in>wsupp(points(L),w)}"
  proof (rule subsetI)
    fix y assume y: "y\<in>local_support(L,C,w)"
    have q: "\<langle>C,y\<rangle>\<in>wsupp(points(L),w)" using y unfolding local_support_def by blast
    show "y\<in>{snd(t). t\<in>wsupp(points(L),w)}" by (rule RepFun_eqI[where a="\<langle>C,y\<rangle>"], rule sym, rule snd_conv, rule q)
  qed
  show ?thesis by (rule Finite_Fin[OF subset_Finite[OF s h]], unfold local_support_def, blast)
qed

lemma local_nonempty:
  assumes a: "oddz(block_total(points(L),w,{C}\<times>C))"
  shows "local_support(L,C,w)\<noteq>0"
proof
  assume n: "local_support(L,C,w)=0"
  have e: "wsupp(points(L),w)\<inter>({C}\<times>C)=0" using n unfolding local_support_def by blast
  have "oddz(#0)" using a unfolding block_total_def by (simp only: e isum_zero)
  then show False by simp
qed

definition marker :: "[i,i,i,i,i]\<Rightarrow>i" where
  "marker(L,B,f,C,x) \<equiv> remainder_at(points(L),B,f,wu(points(L),\<langle>C,x\<rangle>))"

lemma marker_same:
  assumes f: "zcoords(points(L),even_blocks(L),B,f)" and c: "C\<in>L" and x: "x\<in>C" and y: "y\<in>C"
  shows "marker(L,B,f,C,x)=marker(L,B,f,C,y)"
  unfolding marker_def by (rule same_remainder[OF even_group f wu_ok[OF tagged_point[OF c x]]
    wu_ok[OF tagged_point[OF c y]] even_doubles[OF wu_ok[OF tagged_point[OF c y]]] eb_transfer[OF c x y]])

lemma marker_lands:
  assumes f: "zcoords(points(L),even_blocks(L),B,f)" and c: "C\<in>L" and x: "x\<in>C"
  shows "local_support(L,C,marker(L,B,f,C,x))\<in>Fin(C)-{0}"
proof -
  let ?A="points(L)"
  let ?u="wu(?A,\<langle>C,x\<rangle>)"
  let ?h="round_in(B,f,wd(?A,?u))"
  note a=tagged_point[OF c x] and w=wu_ok[OF tagged_point[OF c x]]
  note d=even_doubles[OF w] and y=round_type[OF f even_doubles[OF w]]
  have one: "block_total(?A,?u,{C}\<times>C)=#1" by (simp add: bt_unit[OF a] x)
  have o: "oddz(block_total(?A,marker(L,B,f,C,x),{C}\<times>C))"
    unfolding marker_def remainder_at_def by (simp only: bt_add_sub(2)[OF w eb_member[OF y]]
       one oddz_sub, simp add: eb_total[OF y c])
  have m: "marker(L,B,f,C,x)\<in>wordsZ(?A)" unfolding marker_def by (rule remainder_member(1)[OF even_group f w d])
  show ?thesis by (rule DiffI[OF local_finite[OF m]], simp add: local_nonempty[OF o])
qed

end
