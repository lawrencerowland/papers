theory Audit_Abelian
  imports Abelian_Choice
begin

section \<open>Machine checks for theory ancestry, definitions and proof dependencies\<close>

ML_val \<open>
let
  val base = @{theory ZF}
  val here = @{theory}
  val _ = if Config.get_global here Goal.quick_and_dirty
          then error "Dirty proof mode" else ()
  fun names thy = map Context.theory_long_name (Theory.ancestors_of thy)
  val delta = subtract (op =) (names base) (names here)
  val expected = map (fn n => "Rounding_Choice." ^ n) [
       "Abelian_Choice",
       "Block_Sums",
       "Enumeration",
       "Even_Blocks",
       "Finite_Codes",
       "Finite_Ranks",
       "Finite_Tally",
       "Integer_Words",
       "Multiple_Choice",
       "Next_Point",
       "Ordered_Tests",
       "Rounding"
    ]
  val _ = if sort_strings delta = sort_strings (Context.theory_long_name base :: expected)
          then () else error ("Unexpected import " ^ commas delta)
  fun ax thy = map #1 (Theory.all_axioms_of thy)
  val extra = sort_strings (subtract (op =) (ax base) (ax here))
  val allowed = [
       "Block_Sums.block_total_def_raw",
       "Block_Sums.isum_def_raw",
       "Enumeration.fresh_code_def_raw",
       "Even_Blocks.even_blocks_def_raw",
       "Even_Blocks.local_support_def_raw",
       "Even_Blocks.marker_def_raw",
       "Even_Blocks.points_def_raw",
       "Finite_Codes.before_code_def_raw",
       "Finite_Codes.code_order_def_raw",
       "Finite_Ranks.distinguishing_test_def_raw",
       "Finite_Ranks.test_pick_def_raw",
       "Finite_Ranks.test_ranks_def_raw",
       "Finite_Tally.tally_def_raw",
       "Finite_Tally.tally_ok_def_raw",
       "Integer_Words.NS_ab_def_raw",
       "Integer_Words.oddz_def_raw",
       "Integer_Words.wd_def_raw",
       "Integer_Words.wh_def_raw",
       "Integer_Words.wm_def_raw",
       "Integer_Words.wordsZ_def_raw",
       "Integer_Words.wp_def_raw",
       "Integer_Words.wsupp_def_raw",
       "Integer_Words.wu_def_raw",
       "Integer_Words.wz_def_raw",
       "Integer_Words.zcoords_def_raw",
       "Integer_Words.zsub_def_raw",
       "Multiple_Choice.NS_doubles_def_raw",
       "Multiple_Choice.answer_set_def_raw",
       "Multiple_Choice.even_bases_def_raw",
       "Multiple_Choice.multiples_def_raw",
       "Ordered_Tests.earliest_def_raw",
       "Ordered_Tests.isolates_def_raw",
       "Ordered_Tests.tests_def_raw",
       "Ordered_Tests.wo_set_def_raw",
       "Rounding.remainder_at_def_raw",
       "Rounding.round_in_def_raw"
    ]
  val _ = if extra = allowed then () else error ("Definition check " ^ commas extra)
  fun belongs thy = member (op =) expected (Context.theory_long_name thy)
  val owned = filter belongs (Theory.ancestors_of here)
  fun facts thy = Global_Theory.dest_thms true (Context.parents_of thy) thy
  val exported = maps facts owned
  val thms = map (Thm.transfer here o snd) exported
  val _ = if null (Thm_Deps.all_oracles thms) andalso forall (null o Thm.hyps_of) thms then ()
          else error "Oracle dependency or local hypothesis in exported facts"
  val required = [
       "Abelian_Choice.NS_ab_implies_AC",
       "Abelian_Choice.NS_ab_implies_AC_Pi",
       "Abelian_Choice.doubles_choice_explicit",
       "Abelian_Choice.doubles_imply_AC",
       "Abelian_Choice.even_subgroups_imply_AC",
       "Abelian_Choice.mc_choice",
       "Abelian_Choice.mc_power",
       "Abelian_Choice.mc_wellorder",
       "Abelian_Choice.subgroup_choice_explicit",
       "Enumeration.power_wellorder",
       "Even_Blocks.even_doubles",
       "Even_Blocks.even_group",
       "Multiple_Choice.NS_ab_implies_MC",
       "Multiple_Choice.all_to_doubles",
       "Multiple_Choice.doubles_to_even",
       "Multiple_Choice.even_to_multiple",
       "Multiple_Choice.one_basis",
       "Rounding.remainder_member",
       "Rounding.round_translate",
       "Rounding.same_remainder"
    ]
  val missing = subtract (op =) (map (#1 o #1 o #1) exported) required
  val _ = if null missing andalso not (null thms) then ()
          else error ("Missing result " ^ commas missing)
  val target = @{prop "(\<forall>A H. (H\<subseteq>{x\<in>A -> int. Finite({a\<in>A. x`a\<noteq>#0})} \<and> (\<lambda>a\<in>A. #0)\<in>H \<and>
      (\<forall>x\<in>H. \<forall>y\<in>H. (\<lambda>a\<in>A. x`a $+ y`a)\<in>H \<and> (\<lambda>a\<in>A. x`a $- y`a)\<in>H))
     \<longrightarrow> (\<exists>B f. f\<in>bij(H,{z\<in>B -> int. Finite({b\<in>B. z`b\<noteq>#0})}) \<and>
       (\<forall>x\<in>H. \<forall>y\<in>H. f`(\<lambda>a\<in>A. x`a $+ y`a)=(\<lambda>b\<in>B. (f`x)`b $+ (f`y)`b))))
    \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"}
  val actual = Thm.prop_of @{thm subgroup_choice_explicit}
  val _ = if actual aconv target then () else error "The explicit theorem changed"
  val doubles_target = @{prop "(\<forall>A H. (H\<subseteq>{x\<in>A -> int. Finite({a\<in>A. x`a\<noteq>#0})} \<and> (\<lambda>a\<in>A. #0)\<in>H \<and>
      (\<forall>x\<in>H. \<forall>y\<in>H. (\<lambda>a\<in>A. x`a $+ y`a)\<in>H \<and> (\<lambda>a\<in>A. x`a $- y`a)\<in>H)) \<and>
      (\<forall>w\<in>{x\<in>A -> int. Finite({a\<in>A. x`a\<noteq>#0})}. (\<lambda>a\<in>A. #2 $* (w`a))\<in>H)
     \<longrightarrow> (\<exists>B f. f\<in>bij(H,{z\<in>B -> int. Finite({b\<in>B. z`b\<noteq>#0})}) \<and>
       (\<forall>x\<in>H. \<forall>y\<in>H. f`(\<lambda>a\<in>A. x`a $+ y`a)=(\<lambda>b\<in>B. (f`x)`b $+ (f`y)`b))))
    \<Longrightarrow> \<forall>A. 0\<notin>A \<longrightarrow> (\<exists>f. f\<in>(\<Prod>X\<in>A. X))"}
  val doubles_actual = Thm.prop_of @{thm doubles_choice_explicit}
  val _ = if doubles_actual aconv doubles_target then () else error "The doubles theorem changed"
  val foreign = filter_out (Sign.declared_const base) (Term.add_const_names actual (Term.add_const_names doubles_actual []))
  val _ = if null foreign then () else error ("Unexpected constant " ^ commas foreign)
in
  writeln ("Audit passed for " ^ string_of_int (length owned) ^ " theories, " ^
    string_of_int (length thms) ^ " static facts, " ^
    string_of_int (length required) ^ " required theorems, " ^
    string_of_int (length allowed) ^ " definitions. No additional axioms over ZF. " ^
    "Both explicit theorems match, using only constants already in ZF.")
end
\<close>

end
