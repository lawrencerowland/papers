import Mathlib.Analysis.Analytic.IsolatedZeros
import Water.Shared

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! At a suitably chosen row, any one dry height leaves only finitely
many possible dials. At either end of the fast branch the centre
vanishes. In between, its dependence on the dial is analytic. -/

theorem glue_analytic (hx : 0 < x) : AnalyticAt ℝ expNegInvGlue x := by
  have ha : AnalyticAt ℝ (fun z : ℝ => exp (-z⁻¹)) x :=
    analyticAt_rexp.comp (analyticAt_id.inv hx.ne').neg
  apply ha.congr
  filter_upwards [lt_mem_nhds hx] with z hz
  exact (if_neg (not_le.mpr hz) : expNegInvGlue z = exp (-z⁻¹)).symm

theorem gain_analytic (hu : u ∈ Ioo (99:ℝ) 100) : AnalyticAt ℝ Thread.gain u := by
  have ha : AnalyticAt ℝ (fun x : ℝ => x-99) u := analyticAt_id.sub analyticAt_const
  have hb : AnalyticAt ℝ (fun x : ℝ => 1-(x-99)) u := analyticAt_const.sub ha
  have hd : AnalyticAt ℝ (fun x : ℝ => expNegInvGlue (x-99)) u :=
    (glue_analytic (sub_pos.mpr hu.1)).comp (f := fun x => x-99) ha
  have he : AnalyticAt ℝ (fun x : ℝ => expNegInvGlue (1-(x-99))) u :=
    (glue_analytic (by linarith [hu.2] : 0 < 1-(u-99))).comp (f := fun x => 1-(x-99)) hb
  exact hd.div (hd.add he) (smoothTransition.pos_denom _).ne'

theorem sin_phase (k u : ℝ) : AnalyticAt ℝ (fun x => sin (k*x)) u :=
  analyticAt_sin.comp (show AnalyticAt ℝ (fun x => k*x) u from analyticAt_const.mul analyticAt_id)

theorem wave_analytic (k : ℝ) : AnalyticOnNhd ℝ (fun u => waveAt u k) (Ioo 99 100) :=
  fun u hu => ((gain_analytic hu).mul (sin_phase k u)).div analyticAt_const
    (by norm_num : (8:ℝ) ≠ 0)

theorem sin_finite (hk : 0 < k) :
    {u | u ∈ Icc (99:ℝ) 100 ∧ sin (k*u) = 0}.Finite := by
  by_contra h
  obtain ⟨u,_,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    isCompact_Icc (fun _ h => h.1)
  have hab : AnalyticOnNhd ℝ (fun x => sin (k*x)) univ := fun x _ => sin_phase k x
  have he := hab.eq_of_frequently_eq (g := fun _ => (0:ℝ)) (fun _ _ => analyticAt_const)
    ((accPt_iff_frequently_nhdsNE.mp ha).mono fun _ h => h.2)
  have hz : sin (k*(π/2/k)) = 0 := congrFun he _
  rw [mul_div_cancel₀ _ hk.ne',sin_pi_div_two] at hz
  exact one_ne_zero hz


theorem wave_finite (hk : 0 < k) (hz : sin (k*100) = 0) (a : ℝ) :
    {u | u ∈ Icc (99:ℝ) 100 ∧ waveAt u k = a}.Finite := by
  by_cases ha : a = 0
  · subst a
    refine ((sin_finite hk).insert 99).subset ?_
    rintro u ⟨hu,he⟩
    rcases eq_or_lt_of_le hu.1 with hh|hh
    · exact Or.inl hh.symm
    have hp : 0 < Thread.gain u := smoothTransition.pos_of_pos (sub_pos.mpr hh)
    exact Or.inr ⟨hu,(mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right
      (by norm_num : (8:ℝ) ≠ 0))).resolve_left hp.ne'⟩
  by_contra hin
  obtain ⟨u,hu,hf⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hin
    isCompact_Icc (fun _ h => h.1)
  have hc : Continuous (fun x => waveAt x k) := by unfold waveAt Thread.gain;fun_prop
  have he : ∃ᶠ v in 𝓝[≠] u, waveAt v k = a :=
    (accPt_iff_frequently_nhdsNE.mp hf).mono fun _ h => h.2
  have hval : waveAt u k = a :=
    tendsto_nhds_unique_of_frequently_eq (hc.continuousWithinAt) tendsto_const_nhds he
  have hstart : waveAt 99 k = 0 := by simp [waveAt,Thread.gain]
  have hend : waveAt 100 k = 0 := by rw [waveAt,hz]; ring
  have hm : u ∈ Ioo (99:ℝ) 100 := by
    refine ⟨hu.1.lt_of_ne (fun e => ha ?_),hu.2.lt_of_ne (fun e => ha ?_)⟩
    · rwa [← hval,← e]
    · rwa [← hval,e]
  have hcst := (wave_analytic k).eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => a) (fun _ _ => analyticAt_const) isPreconnected_Ioo hm he
  have hh := hcst.closure hc continuous_const
  rw [closure_Ioo (by norm_num : (99:ℝ) ≠ 100)] at hh
  exact ha ((hh (show (99:ℝ) ∈ Icc 99 100 by norm_num)).symm.trans hstart)


theorem finite_centres (hb : 128 ≤ k) (hz : sin (k*100) = 0) (hn : sin (√k) ≠ 0)
    (a : ℝ) : {u | u ∈ Icc (97:ℝ) 100 ∧ location u k⁻¹ = a}.Finite := by
  have hp : 0 < k := by linarith
  have hlw : {u | u ∈ Icc (97:ℝ) 99 ∧ amplitude u (√k) * sin (√k) = a}.Subsingleton := by
    intro u hu v hv
    exact (decreasing (sqrt_pos_of_pos hp)).injOn hu.1 hv.1
      (mul_right_cancel₀ hn (hu.2.trans hv.2.symm))
  refine (hlw.finite.union (wave_finite hp hz a)).subset ?_
  rintro u ⟨hu,he⟩
  rcases le_total u 99 with h|h
  · have heq := low_wave h (sqrt_pos_of_pos hp) (by rwa [sq_sqrt hp.le])
    rw [sq_sqrt hp.le] at heq
    exact Or.inl ⟨⟨hu.1,h⟩,heq.symm.trans he⟩
  exact Or.inr ⟨⟨h,hu.2⟩,(high_wave h hb).symm.trans he⟩
/-- There are arbitrarily late rows whose dial-to-centre map has
finite fibres on the entire dial. -/
theorem useful_row (M : ℝ) :
    ∃ k > M, 128 ≤ k ∧ ∀ a : ℝ,
       {u | u ∈ Icc (97:ℝ) 100 ∧ location u k⁻¹ = a}.Finite := by
  obtain ⟨L,hl,hm,hk,hs⟩ := later_phase (π/2) M
  rw [sin_pi_div_two] at hs
  obtain ⟨k,⟨hx,hy⟩,hz⟩ := node_near (v := 100) (by norm_num) (sq_nonneg L)
  have hb := hk.trans hx
  have hp : 0 < k := by linarith
  have hL : 0 < L := by linarith
  have h₁ : L ≤ √k := (le_sqrt hL.le hp.le).mpr hx
  have h₂ : √k ≤ L+1 := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hc : cos L = 0 := by nlinarith [sin_sq_add_cos_sq L]
  have hn : sin (√k) ≠ 0 := by
    have hg : 0 < cos (√k-L) := by nlinarith [one_sub_sq_div_two_le_cos (x := √k-L)]
    convert hg.ne' using 1
    rw [cos_sub,hc,hs];ring
  exact ⟨k,hm.trans_le hx,hb,finite_centres hb hz hn⟩

end Water.Track
