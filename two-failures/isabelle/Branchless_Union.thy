section \<open>Combining supports without acquiring a branch\<close>
theory Branchless_Union imports Outside_Colours
begin

text \<open>All calculations here take place in the ground on the tree of
  indices. Well-foundedness is formulated by terminal elements of
  subsets, so no infinite path is selected in this proof.\<close>

theorem shared_base_union:
  assumes e: "terminal_parts(E,J)" "ancestors(T,E,J)"
    and b: "\<And>F. F\<in>S \<Longrightarrow> F\<subseteq>T" and c: "\<And>F. F\<in>S \<Longrightarrow> ancestors(T,F,J)"
    and a: "\<And>F. F\<in>S \<Longrightarrow> terminal_parts(F,J)"
    and d: "\<And>F G. \<lbrakk>F\<in>S; G\<in>S; F\<noteq>G\<rbrakk> \<Longrightarrow> F\<inter>G\<subseteq>E"
  shows "terminal_parts(\<Union>S,J)"
proof (unfold terminal_parts_def, intro ballI impI)
  fix A assume u: "A\<in>Pow(\<Union>S)" and n: "A\<noteq>0"
  show "\<exists>x\<in>A. \<forall>y\<in>A. \<not>J(x,y)"
  proof (cases "A\<subseteq>E")
    case True
    show ?thesis by (rule mp[OF bspec[OF e(1)[unfolded terminal_parts_def] PowI[OF True]] n])
  next
    case False
    obtain v F where v: "v\<in>A" "v\<in>F" "v\<notin>E" and f: "F\<in>S" using u False by blast
    let ?B = "(A\<inter>F)-E"
    have r: "?B\<in>Pow(F)" "?B\<noteq>0" using v by blast+
    obtain x where x: "x\<in>?B" "\<forall>y\<in>?B. \<not>J(x,y)"
      using mp[OF bspec[OF a[OF f, unfolded terminal_parts_def] r(1)] r(2)] by blast
    have l: "x\<in>A" "x\<in>F" "x\<notin>E" using x(1) by auto
    have xt: "x\<in>T" by (rule subsetD[OF b[OF f] l(2)])
    show ?thesis
    proof (rule bexI[OF _ l(1)], intro ballI notI)
      fix y assume y: "y\<in>A" "J(x,y)"
      obtain G where g: "G\<in>S" "y\<in>G" using y(1) u by blast
      have yg: "x\<in>G" using c[OF g(1)] xt y(2) g(2) unfolding ancestors_def by blast
      have k: "y\<notin>E" using e(2) xt y(2) l(3) unfolding ancestors_def by blast
      have w: "F=G"
      proof (rule ccontr)
        assume ne: "F\<noteq>G"
        have z: "x\<in>E" by (rule subsetD[OF d[OF f g(1) ne] IntI[OF l(2) yg]])
        show False by (rule notE[OF l(3) z])
      qed
      have m: "y\<in>?B" using k y(1) g(2) w by auto
      show False by (rule notE[OF bspec[OF x(2) m] y(2)])
    qed
  qed
qed

end
