import Water.Passage

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Echo
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Sample both phases in the same turn. The small factor that
is removed is identical for every phase being compared. -/

theorem phase_large (t : ℝ) :
    Tendsto (fun n : ℕ => t+n*(2*π)) atTop atTop :=
  tendsto_atTop_add_const_left _ t
    (Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop)

theorem rows_tend (hu : 0 < u) (t : ℝ) :
    Tendsto (station u t) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop (phase_large t),?_⟩
  filter_upwards [(phase_large t).eventually (eventually_gt_atTop 0)] with n hn
  exact div_pos hu hn

theorem rows_small (hu : 0 < u) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, station u t n ∈ Ioc (0:ℝ) (1/128) :=
  (rows_tend hu t).eventually (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/128))

theorem phase_at (hu : 0 < u) (n : ℕ) (_ht : 0 < t+n*(2*π)) :
    u / station u t n = t+n*(2*π) := by
  unfold station
  field_simp

theorem crest_at (hu : 0 < u) (n : ℕ) (ht : 0 < t+n*(2*π))
    (hh : station u t n ≤ 1/128) : centre u (station u t n) = radius u*sin t := by
  rw [centre_near _ hh,wave,← div_eq_mul_inv,phase_at hu n ht,sin_add_nat_mul_two_pi,
    radius];ring

variable {L : ℝ → ℝ}

theorem inside_strip (hu : 0 < u) (hl : Tendsto L (𝓝[>] 0) (𝓝 c))
    (hd : ∀ y ∈ Ioc (0:ℝ) 1, 400 ≤ bank u (L y,y)) : |c| ≤ 1/16 := by
  apply le_of_tendsto (hl.comp (rows_tend hu 0)).abs
  filter_upwards [rows_small hu 0,(phase_large 0).eventually
    (eventually_gt_atTop 0)] with n hn he
  have hv := trap (u := setting u (station u 0 n))
    (show station u 0 n ∈ Ioc (0:ℝ) 2 from ⟨hn.1,by linarith [hn.2]⟩)
    (hd (station u 0 n) ⟨hn.1,by linarith [hn.2]⟩)
  rw [Thread.row,crest_at hu n he hn.2,sin_zero,mul_zero,sub_zero] at hv
  exact hv.le

def normal (u : ℝ) (n : ℕ) := exp (-(n*(2*π))/(4*u))

theorem normal_row (hu : 0 < u) (n : ℕ) (ht : 0 < t+n*(2*π)) :
    q (station u t n) = normal u n * exp (-t/(4*u)) := by
  rw [q_exp (show 0 < station u t n from div_pos hu ht),normal,← exp_add]
  congr 1
  unfold station
  field_simp
  ring

def read (u : ℝ) (L : ℝ → ℝ) (t : ℝ) (n : ℕ) :=
  (bank u (L (station u t n),station u t n)-400) / normal u n

theorem exact_read (hu : 0 < u) (n : ℕ) (ht : 0 < t+n*(2*π))
    (hs : station u t n ∈ Ioc (0:ℝ) (1/128)) (hx : |x| ≤ 8/5) :
    (bank u (x,station u t n)-400) / normal u n =
      exp (-t/(4*u)) * (crest (station u t n) * osc u x t -
        q (station u t n)*base (station u t n)) := by
  have h0 : normal u n ≠ 0 := (exp_pos _).ne'
  rw [Echo.height hx hs,phase_at hu n ht,osc,osc,sin_add_nat_mul_two_pi,
    normal_row hu n ht]
  field_simp

theorem limiting_read (hu : 0 < u) (hl : Tendsto L (𝓝[>] 0) (𝓝 c))
    (hc : |c| ≤ 1/16) (t : ℝ) :
    Tendsto (read u L t) atTop (𝓝 (crest 0 * profile u c t)) := by
  let H := fun p : Plane => exp (-t/(4*u)) *
    (crest p.2 * osc u p.1 t - q p.2 * base p.2)
  have hh : Continuous H := by
    have ht := bump_smooth.continuous
    have he := crest_smooth.continuous
    have hq := q_smooth.continuous
    have hb := base_smooth.continuous
    unfold H osc
    fun_prop
  have ha := rows_tend hu t
  have hx := hl.comp ha
  have he := (hh.tendsto (c,0)).comp (hx.prodMk_nhds (tendsto_nhdsWithin_iff.mp ha).1)
  rw [show H (c,0) = crest 0 * profile u c t by simp [H,profile];ring] at he
  refine he.congr' ?_
  filter_upwards [rows_small hu t,(phase_large t).eventually (eventually_gt_atTop 0),
    hx.abs.eventually_le_const (show |c| < 8/5 by linarith)] with n hs ht hL
  exact (exact_read hu n ht hs hL).symm


theorem necessary (hu : 0 < u) (h : feasible (terrain u) 400) :
    ∃ c : ℝ, |c| ≤ 1/16 ∧ Antitone (profile u c) := by
  rw [terrain,move_bills,move_bills] at h
  obtain ⟨c,L,hl,hd,hm⟩ := monotone_exit h
  have hc := inside_strip hu hl hd
  refine ⟨c,hc,fun s t hst => ?_⟩
  apply le_of_mul_le_mul_left _ crest_pos
  apply le_of_tendsto_of_tendsto (limiting_read hu hl hc t)
    (limiting_read hu hl hc s)
  filter_upwards [rows_small hu s,rows_small hu t,(phase_large s).eventually
    (eventually_gt_atTop 0)] with n hs ht hs'
  have hr : station u t n ≤ station u s n :=
    div_le_div_of_nonneg_left hu.le hs' (add_le_add_right hst _)
  exact div_le_div_of_nonneg_right
    (sub_le_sub (hm (show station u t n ∈ Ioc (0:ℝ) 1 from
      ⟨ht.1,by linarith [ht.2]⟩) ⟨hs.1,by linarith [hs.2]⟩ hr) (le_refl (400:ℝ))) (exp_pos _).le

end Water.Echo
