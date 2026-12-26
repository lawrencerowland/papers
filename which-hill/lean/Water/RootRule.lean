import Water.RootBank

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open Wrap Spiral

def rule (u : ℝ) : RowLaw :=
  ⟨setting u,centre u,row u,fun _ h => centre_limit u h,smooth u⟩

def terrain (u : ℝ) := (bank u ∘ across.map) ∘ wrap.map
theorem valid (u : ℝ) : Admissible (bank u) := (rule u).valid
theorem actual (u : ℝ) : Admissible (terrain u) := (rule u).actual
theorem fixed_pass (u : ℝ) : link (terrain u) 400 ∧ bestPass (terrain u) = 400 :=
  (rule u).fixed_pass

theorem motion : ContDiff ℝ ∞ (fun p : ℝ × Plane => terrain p.1 p.2) := by
  have hh : ContDiff ℝ ∞ (fun p : ℝ × Plane => (p.1,across.map (wrap.map p.2))) :=
    contDiff_fst.prodMk (across.smooth.comp (wrap.smooth.comp contDiff_snd))
  have h := RootRidge.joint.comp hh
  exact h

theorem still (hu : 99 ≤ u) : terrain u = Last.hill 0 := by
  funext p
  change (rule u).terrain (p.1,p.2) = _
  rw [RowLaw.fibre]
  simp only [rule,setting,wave,gain,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu),
    zero_mul,arcsin_zero]

theorem gain_one (hu : u ≤ 98) : gain u = 1 :=
  smoothTransition.one_of_one_le (by linarith : 1 ≤ 99-u)
theorem gain_lt (hu : 98 < u) : gain u < 1 :=
  smoothTransition.lt_one_of_lt_one (by linarith : 99-u < 1)

theorem bonus_off (hu : 98 ≤ u) : bonus u = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu)
theorem bonus_on (hu : u < 98) : 0 < bonus u :=
  smoothTransition.pos_of_pos (sub_pos.mpr hu)

theorem swing_near (u : ℝ) (hy : y ≤ 1/128) :
    centre u y = gain u*(1+bonus u*√y)*sin (phase y)/16 := by
  rw [centre_near _ hy,wave]
  ring

end Water.RootRidge
