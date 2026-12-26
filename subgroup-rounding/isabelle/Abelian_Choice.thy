theory Abelian_Choice
 imports Multiple_Choice Enumeration
begin

section \<open>Multiple choice implies choice in pure ZF\<close>

text \<open>First handle a power set with well-orderable positions. Multiple
choice gives a finite answer for every nonempty subset simultaneously.
Finite tests give one candidate. The passage from powers of ordinals
to arbitrary sets uses Foundation and transitive closure.\<close>

theorem mc_power:
  assumes m: "multiples" and w: "wo_set(A)"
  shows "wo_set(Pow(A))"
proof -
  let ?Y="Pow(A)"
  let ?L="Pow(?Y)-{0}"
  have u: "0\<notin>?L" by blast
  obtain s where s: "s\<in>(\<Prod>C\<in>?L. Fin(C)-{0})" using mp[OF spec[OF m[unfolded multiples_def]] u] by blast
  obtain r where r: "well_ord(tests(A),r)" using wo_tests[OF w] unfolding wo_set_def by blast
  show ?thesis
  proof (rule wellorder_by_next[where H="\<lambda>i g. test_pick(A,r,s`(?Y-range(g)))"])
    fix i g assume i: "i\<in>jump_cardinal(?Y)" and g: "g\<in>inj(i,?Y)" and n: "?Y-range(g)\<noteq>0"
    let ?C="?Y-range(g)"
    have c: "?C\<in>?L" using n by blast
    note q=apply_type[OF s c]
    have t: "s`?C\<in>Fin(?Y)" by (rule Fin_mono[THEN subsetD, OF _ DiffD1[OF q]], blast)
    have d: "s`?C\<noteq>0" using DiffD2[OF q] by simp
    show "test_pick(A,r,s`?C)\<in>?C" by (rule subsetD[OF FinD[OF DiffD1[OF q]] test_pick_in[OF r t d]])
  qed
qed

theorem mc_wellorder: "multiples \<Longrightarrow> \<forall>Y. wo_set(Y)"
  by (rule allI, rule power_wellorder, rule mc_power, assumption, rule wo_ord, assumption)

theorem mc_choice:
  "multiples \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule every_set_wellordered_choice[OF mc_wellorder], assumption)

section \<open>Three formulations of the hypothesis\<close>

theorem even_subgroups_imply_AC:
  "even_bases \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule mc_choice[OF even_to_multiple], assumption)

theorem doubles_imply_AC:
  "NS_doubles \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule even_subgroups_imply_AC[OF doubles_to_even], assumption)

theorem NS_ab_implies_AC:
  "NS_ab \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule doubles_imply_AC[OF all_to_doubles], assumption)

theorem NS_ab_implies_AC_Pi:
  assumes n: "NS_ab" and b: "\<And>x. x\<in>A \<Longrightarrow> \<exists>y. y\<in>B(x)"
  shows "\<exists>f. f\<in>Pi(A,B)"
proof -
  let ?D="{B(x). x\<in>A}"
  have d: "0\<notin>?D" using b by blast
  obtain g where g: "g\<in>(\<Prod>X\<in>?D. X)" using mp[OF spec[OF NS_ab_implies_AC[OF n]] d] by blast
  show ?thesis by (rule exI[where x="\<lambda>x\<in>A. g`B(x)"], rule lam_type, rule apply_type[OF g], rule RepFunI, assumption)
qed

section \<open>The forward implication with all project-specific definitions unfolded\<close>

theorem subgroup_choice_explicit:
  "(\<forall>A H. (H\<subseteq>{x\<in>A -> int. Finite({a\<in>A. x`a\<noteq>#0})} \<and> (\<lambda>a\<in>A. #0)\<in>H \<and>
      (\<forall>x\<in>H. \<forall>y\<in>H. (\<lambda>a\<in>A. x`a $+ y`a)\<in>H \<and> (\<lambda>a\<in>A. x`a $- y`a)\<in>H))
     \<longrightarrow> (\<exists>B f. f\<in>bij(H,{z\<in>B -> int. Finite({b\<in>B. z`b\<noteq>#0})}) \<and>
       (\<forall>x\<in>H. \<forall>y\<in>H. f`(\<lambda>a\<in>A. x`a $+ y`a)=(\<lambda>b\<in>B. (f`x)`b $+ (f`y)`b))))
    \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule NS_ab_implies_AC[unfolded NS_ab_def zsub_def zcoords_def wordsZ_def wsupp_def wz_def wp_def wm_def], assumption)

theorem doubles_choice_explicit:
  "(\<forall>A H. (H\<subseteq>{x\<in>A -> int. Finite({a\<in>A. x`a\<noteq>#0})} \<and> (\<lambda>a\<in>A. #0)\<in>H \<and>
      (\<forall>x\<in>H. \<forall>y\<in>H. (\<lambda>a\<in>A. x`a $+ y`a)\<in>H \<and> (\<lambda>a\<in>A. x`a $- y`a)\<in>H)) \<and>
      (\<forall>w\<in>{x\<in>A -> int. Finite({a\<in>A. x`a\<noteq>#0})}. (\<lambda>a\<in>A. #2 $* (w`a))\<in>H)
     \<longrightarrow> (\<exists>B f. f\<in>bij(H,{z\<in>B -> int. Finite({b\<in>B. z`b\<noteq>#0})}) \<and>
       (\<forall>x\<in>H. \<forall>y\<in>H. f`(\<lambda>a\<in>A. x`a $+ y`a)=(\<lambda>b\<in>B. (f`x)`b $+ (f`y)`b))))
    \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"
  by (rule doubles_imply_AC[unfolded NS_doubles_def zsub_def zcoords_def wordsZ_def wsupp_def wz_def wp_def wm_def wd_def], assumption)

end
