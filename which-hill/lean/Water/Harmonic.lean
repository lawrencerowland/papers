import Water.Calls

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

open Detour

/-! The harmonic obstruction uses only first visits. No smoothness,
no minimum speed and no monotonicity in either map coordinate
are assumed of the walker. -/

theorem separation (hu : 1/2 ≤ gain u) (hy : y ∈ Ioc (0:ℝ) (1/128))
    (hz : z ∈ Ioc (0:ℝ) (1/128)) (ha : centre u y = gain u/8)
    (hb : centre u z = -(gain u/8)) {a b : ℝ} (h : 400 ≤ bank u (a,y))
    (h' : 400 ≤ bank u (b,z)) : y/256 < a-b := by
  have hy' := shoulder ⟨hy.1,by linarith [hy.2]⟩ h
  have hz' := shoulder ⟨hz.1,by linarith [hz.2]⟩ h'
  rw [ha,abs_lt] at hy'
  rw [hb,abs_lt] at hz'
  linarith [hz.1]

theorem tiny_in (hy : y ∈ Ioc (0:ℝ) (1/128)) : y ∈ times :=
  ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem step_price (hu : 0 < u) (n : ℕ) :
    (u/(512*π)) / (↑(n+1:ℕ):ℝ) ≤ station u (π/2) n / 256 := by
  unfold station
  push_cast
  field_simp
  nlinarith [mul_pos hu Real.pi_pos]

theorem impossible (hu : 1/2 ≤ gain u) (h : finiteAt (bank u) 400) : False := by
  have hp : 0 < u := by linarith [large_pos (show 0 < gain u by linarith)]
  obtain ⟨X,V,hs,hd⟩ := earlier h
  obtain ⟨N,_,hN⟩ := late hp (show (0:ℝ) < 1/128 by norm_num)
  let R := fun n : ℕ => station u (π/2) (n+N)
  let L := fun n : ℕ => station u (π/2+π) (n+N)
  have hr (n : ℕ) : R n ∈ Ioc (0:ℝ) (1/128) := hN _ (Nat.le_add_left _ _) _ (by positivity)
  have hl (n : ℕ) : L n ∈ Ioc (0:ℝ) (1/128) := hN _ (Nat.le_add_left _ _) _ (by positivity)
  have hm : MonotoneOn V times := fun _ ha _ hb h =>
    sub_nonneg.mp ((abs_nonneg _).trans (hd _ ha _ hb h))
  refine no_harmonic (V := fun n => V (R n)) (m := V (-1)) (N+1)
    (show 0 < u/(512*π) by positivity) (fun n =>
      hm (by norm_num [times]) (tiny_in (hr n)) (tiny_in (hr n)).1) ?_
  intro n
  have hp₁ : centre u (R n) = gain u/8 := by
    rw [pulse hp (by positivity : 0 < π/2) (hr n).2,sin_pi_div_two,mul_one]
  have hp₂ : centre u (L n) = -(gain u/8) := by
    rw [pulse hp (by positivity : 0 < π/2+π) (hl n).2,sin_add_pi,sin_pi_div_two]
    ring
  have hlr : L n ≤ R n :=
    Thread.descent hp (by positivity : 0 < π/2) (by linarith [Real.pi_pos])
  have hrl : R (n+1) ≤ L n := by
    apply Thread.descent hp (by positivity : 0 < π/2+π)
    push_cast
    linarith [Real.pi_pos]
  have he := separation hu (hr n) (hl n) hp₁ hp₂
    (hs _ (tiny_in (hr n))) (hs _ (tiny_in (hl n)))
  have hb : V (R (n+1)) ≤ V (L n) := hm (tiny_in (hr _)) (tiny_in (hl n)) hrl
  rw [← Nat.add_assoc]
  exact (step_price hp (n+N)).trans (he.le.trans ((le_abs_self _).trans
    ((hd _ (tiny_in (hl n)) _ (tiny_in (hr n)) hlr).trans (sub_le_sub_left hb _))))

theorem finite_iff (u : ℝ) : finiteAt (terrain u) 400 ↔ u < 199/2 := by
  rw [← dial_lt]
  constructor
  · exact fun h => lt_of_not_ge fun he => impossible he (move_finite across (move_finite wrap h))
  intro h
  obtain ⟨_,hd⟩ := finite_route h
  exact trip_finite hd

theorem time_iff (u : ℝ) : (∃ d, crosses (terrain u) 400 d) ↔ u < 199/2 := by
  constructor
  · rintro ⟨_,h⟩
    exact (finite_iff u).mp (trip_finite h)
  exact fun h => finite_route ((dial_lt u).mpr h)

theorem forced_far (hu : 199/2 ≤ u) (D : ℝ) :
    ∃ ε > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) ε,
      (∃ d, crosses (terrain u) (400-δ) d) ∧
        ∀ d, crosses (terrain u) (400-δ) d → D < d := by
  have h : ¬ ∀ δ : ℝ, 0 < δ → crosses (terrain u) (400-δ) D := by
    intro he
    exact hu.not_gt ((time_iff u).mp ⟨D,close_floor (actual u).smooth.continuous he⟩)
  push Not at h
  obtain ⟨ε,hε,hx⟩ := h
  refine ⟨ε,hε,fun δ hd => ⟨known (actual u) ?_,fun _ he => lt_of_not_ge fun h' =>
    hx (lower (longer he h') (sub_le_sub_left hd.2 _))⟩⟩
  rw [(fixed_pass u).2]
  exact sub_lt_self _ hd.1

end Water.Thread
