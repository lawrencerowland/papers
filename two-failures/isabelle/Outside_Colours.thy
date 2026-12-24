section \<open>The obstruction supplied by the symmetric extension\<close>
theory Outside_Colours imports Colour_Filter
begin

definition terminal_parts :: "[i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "terminal_parts(E,J) \<equiv> \<forall>A\<in>Pow(E). A\<noteq>0 \<longrightarrow> (\<exists>x\<in>A. \<forall>y\<in>A. \<not>J(x,y))"

definition same_outside :: "[i,i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "same_outside(T,E,W,J) \<equiv> \<forall>x\<in>T-E. \<forall>y. \<forall>z.
    J(x,y) \<and> J(x,z) \<and> \<langle>y,0\<rangle>\<in>W \<longrightarrow> \<langle>z,0\<rangle>\<in>W"

definition tree_supports :: "[i,i,[i,i]\<Rightarrow>o]\<Rightarrow>o" where
  "tree_supports(T,r,J) \<equiv> \<forall>W\<in>Pow(tokens(T,r)). \<exists>E\<in>Pow(T).
    terminal_parts(E,J) \<and> same_outside(T,E,W,J)"

text \<open>The exterior law only concerns the zeroes. The hypothesis
  tree_supports is a statement inside the model. Its derivation
  from forcing and the support ideal is in the paper.\<close>

lemma only_inside:
  assumes s: "splitting(T,r,W,J)" and e: "same_outside(T,E,W,J)" and rt: "r\<in>T"
  shows "seen(r,W)\<subseteq>E"
proof
  fix x assume x: "x\<in>seen(r,W)"
  have w: "W\<subseteq>tokens(T,r)" "consistent_bits(W)" "\<forall>v\<in>seen(r,W). fork_at(W,v,J)"
    using s unfolding splitting_def by auto
  have a: "x\<in>T" using rt w(1) x unfolding tokens_def seen_def by blast
  obtain y z where y: "J(x,y)" "\<langle>y,0\<rangle>\<in>W" and z: "J(x,z)" "\<langle>z,1\<rangle>\<in>W"
    using bspec[OF w(3) x] unfolding fork_at_def by blast
  show "x\<in>E"
  proof (rule ccontr)
    assume "x\<notin>E"
    then have b: "x\<in>T-E" using a by simp
    have u: "\<langle>z,0\<rangle>\<in>W"
      by (rule mp[OF spec[OF spec[OF bspec[OF e[unfolded same_outside_def] b], of y], of z]
          conjI[OF y(1) conjI[OF z(1) y(2)]]])
    show False using w(2) u z(2) unfolding consistent_bits_def by blast
  qed
qed

lemma no_splitting:
  assumes c: "tree_supports(T,r,J)" and rt: "r\<in>T"
  shows "\<not>splitting(T,r,W,J)"
proof
  assume s: "splitting(T,r,W,J)"
  have w: "W\<in>Pow(tokens(T,r))" "\<forall>v\<in>seen(r,W). fork_at(W,v,J)" using s unfolding splitting_def by auto
  obtain E where e: "terminal_parts(E,J)" "same_outside(T,E,W,J)"
    using bspec[OF c[unfolded tree_supports_def] w(1)] by blast
  have u: "seen(r,W)\<in>Pow(E)" by (rule PowI[OF only_inside[OF s e(2) rt]])
  have n: "seen(r,W)\<noteq>0" unfolding seen_def by simp
  obtain x where x: "x\<in>seen(r,W)" "\<forall>y\<in>seen(r,W). \<not>J(x,y)"
    using mp[OF bspec[OF e(1)[unfolded terminal_parts_def] u] n] by blast
  obtain y where y: "J(x,y)" "\<langle>y,0\<rangle>\<in>W" using bspec[OF w(2) x(1)] unfolding fork_at_def by blast
  have "y\<in>seen(r,W)" using y(2) unfolding seen_def by blast
  then show False using y(1) x(2) by blast
qed

theorem no_directed_solution:
  assumes t: "rooted(T,r,d,J)" and c: "tree_supports(T,r,J)"
    and f: "directed_in(records(T,r,d,J),F)"
  shows "\<not>meets_heights(F,r,d)"
proof
  assume h: "meets_heights(F,r,d)"
  have r: "r\<in>T" using t unfolding rooted_def by simp
  show False by (rule notE[OF no_splitting[OF c r] filter_splits[OF t f h]])
qed

end
