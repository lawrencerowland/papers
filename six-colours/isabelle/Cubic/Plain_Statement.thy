theory Plain_Statement
  imports Mean_To_Samples
begin

section \<open>The statement in ordinary HOL types, with all project definitions expanded\<close>

lemma both_below:
  "(\<forall>A\<subseteq>Y. \<forall>B\<subseteq>Y. P A B) = (\<forall>A B. A\<subseteq>Y \<longrightarrow> B\<subseteq>Y \<longrightarrow> P A B)"
  by blast

theorem no_cubic_mean:
  "\<not> (\<exists>mu :: (int \<times> int \<times> int) set set \<Rightarrow> real.
       mu {F. finite F} = 1 \<and>
       (\<forall>A\<subseteq>{F. finite F}. 0 \<le> mu A) \<and>
       (\<forall>A\<subseteq>{F. finite F}. \<forall>B\<subseteq>{F. finite F}. A \<inter> B = {} \<longrightarrow> mu (A\<union>B) = mu A + mu B) \<and>
       (\<forall>K. finite K \<longrightarrow> mu {F. finite F \<and> K\<subseteq>F} = 1) \<and>
       (\<forall>g. bij g \<longrightarrow>
          (\<exists>r::int. \<forall>x. abs (fst x - fst (g x)) \<le> r \<and>
                 abs (fst (snd x) - fst (snd (g x))) \<le> r \<and>
                 abs (snd (snd x) - snd (snd (g x))) \<le> r) \<longrightarrow>
             (\<forall>A\<subseteq>{F. finite F}. mu ((\<lambda>F. g ` F) ` A) = mu A)))"
  using cubic_obstruction
  unfolding extensively_amenable_def extensive_mean_def finite_mass_def Pfin_def
    cone_def wobbling_def box_step_def
  by (simp only: both_below Ball_def mem_Collect_eq conj_assoc imp_conjL not_False_eq_True)

end
