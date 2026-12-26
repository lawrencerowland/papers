theory Regular_End
  imports Regular_Limit Marginal_Limit
begin

section \<open>The periodic edge colouring admits an extensive invariant mean\<close>

theorem regular_good:
  "extensively_amenable (encoded ` six (local_bit (\<lambda>_. id)) across_face)"
  by (rule asymptotic_mean[where p=regular_mass], rule regular_prob,
      rule regular_cones, assumption, rule regular_invariant, assumption)

end
