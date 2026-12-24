section \<open>Splitting nodes subject to a set of allowed colours\<close>
theory Supply imports Closing_Paths
begin

text \<open>The allowed set will either be unrestricted, or be the graph
  of a partial colouring that already splits every one of its nodes.\<close>

definition colour_supply :: "[i,i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "colour_supply(T,r,W,J) \<equiv> \<forall>p\<in>palettes(T,r). p\<subseteq>W \<longrightarrow>
    (\<forall>x\<in>seen(r,p). \<exists>y\<in>T. \<exists>z\<in>T. J(x,y) \<and> J(x,z) \<and> y\<noteq>z \<and>
      \<langle>y,0\<rangle>\<in>W \<and> \<langle>z,1\<rangle>\<in>W \<and> \<langle>y,1\<rangle>\<notin>p \<and> \<langle>z,0\<rangle>\<notin>p)"

definition splitting :: "[i,i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "splitting(T,r,W,J) \<equiv> W\<subseteq>tokens(T,r) \<and> consistent_bits(W) \<and>
     ancestors(T,seen(r,W),J) \<and> (\<forall>x\<in>seen(r,W). fork_at(W,x,J))"

lemma freely_supply:
  assumes rt: "rooted(T,r,d,J)" and h: "fresh_pair(T,J)"
  shows "colour_supply(T,r,tokens(T,r),J)"
proof (unfold colour_supply_def, intro ballI impI)
  fix p x assume p: "p\<in>palettes(T,r)" and x: "x\<in>seen(r,p)"
  have a: "r\<in>T" using rt unfolding rooted_def by blast
  have f: "seen(r,p)\<in>Fin(T)" by (rule seen_fin[OF a p])
  have t: "x\<in>T" by (rule subsetD[OF FinD[OF f] x])
  obtain y z where y: "y\<in>T" "J(x,y)" "y\<notin>seen(r,p)" and z: "z\<in>T" "J(x,z)" "z\<notin>seen(r,p)" and v: "y\<noteq>z"
    using bspec[OF bspec[OF h[unfolded fresh_pair_def] t] f] by blast
  show "\<exists>y\<in>T. \<exists>z\<in>T. J(x,y) \<and> J(x,z) \<and> y\<noteq>z \<and>
      \<langle>y,0\<rangle>\<in>tokens(T,r) \<and> \<langle>z,1\<rangle>\<in>tokens(T,r) \<and> \<langle>y,1\<rangle>\<notin>p \<and> \<langle>z,0\<rangle>\<notin>p"
    by (rule bexI[OF _ y(1)], rule bexI[OF _ z(1)], use y z v branch_data[OF rt t y(2)]
      branch_data[OF rt t z(2)] in \<open>auto simp: tokens_def seen_def\<close>)
qed


lemma split_supply:
  assumes h: "splitting(T,r,W,J)"
  shows "colour_supply(T,r,W,J)"
proof (unfold colour_supply_def, intro ballI impI)
  fix p x assume u: "p\<subseteq>W" and x: "x\<in>seen(r,p)"
  have w: "x\<in>seen(r,W)" by (rule subsetD[OF seen_mono[OF u] x])
  have "fork_at(W,x,J)" using h w unfolding splitting_def by blast
  then obtain y z where a: "J(x,y)" "\<langle>y,0\<rangle>\<in>W" and b: "J(x,z)" "\<langle>z,1\<rangle>\<in>W" unfolding fork_at_def by blast
  have f: "W\<subseteq>tokens(T,r)" and c: "consistent_bits(W)" using h unfolding splitting_def by auto
  have y: "y\<in>T" and z: "z\<in>T" using subsetD[OF f a(2)] subsetD[OF f b(2)] unfolding tokens_def by auto
  show "\<exists>y\<in>T. \<exists>z\<in>T. J(x,y) \<and> J(x,z) \<and> y\<noteq>z \<and>
      \<langle>y,0\<rangle>\<in>W \<and> \<langle>z,1\<rangle>\<in>W \<and> \<langle>y,1\<rangle>\<notin>p \<and> \<langle>z,0\<rangle>\<notin>p"
    by (rule bexI[OF _ y], rule bexI[OF _ z], use a b c u in \<open>unfold consistent_bits_def, blast\<close>)
qed

end
