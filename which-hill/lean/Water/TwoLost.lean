import Water.MissedPoint

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-- Even knowing the exact preliminary difference, a first further
height followed by a whole column of heights can leave two distinct
dials. Both may have all four walking answers negative. -/
theorem last_column :
    ∃ p ∈ frame, 0 < p.1 ∧ ∃ z < reference p, ∀ (a : Plane) (next : ℝ → ℝ),
      ∃ t s : ℝ, film t p = z ∧ film s p = z ∧
        film t a = film s a ∧
        (∀ y : ℝ, film t (next (film t a),y) = film s (next (film s a),y)) ∧
        Compass.index t ≠ Compass.index s ∧
        400 ∉ floors (film t) ∧ 400 ∉ floors (film s) := by
  obtain ⟨M,hM,hw⟩ := Survey.get_repeats
  obtain ⟨c,hc,hr⟩ := Survey.time_bands 2
    (inv_pos.mpr (by linarith : (0:ℝ)<M))
  let k := c⁻¹
  have hk : 1000000 ≤ k := by
    have h₁ := (lt_inv_comm₀ hc.1 (by linarith : 0 < M)).mp hc.2
    exact hM.trans h₁.le
  obtain ⟨hp,hz,D,hD,hb⟩ := Survey.actual_change hk
  have h (t : ℝ) (ht : c < t) (hu : Compass.index t ∈ Survey.zone)
      (hh : Compass.index t ∉ D) : film t (k⁻¹,0) = foot k⁻¹ := by
    have hx : k⁻¹ < t := by simpa [k] using ht
    rw [Compass.full (p:=(k⁻¹,0)) hx (hc.1.trans ht)]
    exact hb _ hu hh
  refine ⟨_,hp,show 0 < k⁻¹ from inv_pos.mpr (by linarith),_,hz,fun a next => ?_⟩
  obtain ⟨t,ht,s,hs,hu,hv,hu',hv',hne,he,he'⟩ :=
    Survey.together hM hw hD hc.1 hr a next
  exact ⟨t,s,h t ht hu hu',h s hs hv hv',he,he',hne,Survey.blocked hu,Survey.blocked hv⟩

theorem two_can_miss :
    ∃ p ∈ frame, 0 < p.1 ∧ ∃ z < reference p, ∀ (a : Plane) (b : ℝ → Plane),
      ∃ t s : ℝ, film t p = z ∧ film s p = z ∧
        film t a = film s a ∧ film t (b (film t a)) = film s (b (film s a)) ∧
        Compass.index t ≠ Compass.index s ∧
        400 ∉ floors (film t) ∧ 400 ∉ floors (film s) := by
  obtain ⟨p,hp,hx,z,hz,hw⟩ := last_column
  refine ⟨p,hp,hx,z,hz,fun a b => ?_⟩
  obtain ⟨t,s,ht,hs,he,ha,hne,h₁,h₂⟩ := hw a (fun r => (b r).1)
  refine ⟨t,s,ht,hs,he,?_,hne,h₁,h₂⟩
  rw [he] at ha ⊢
  exact ha (b (film s a)).2

end Water.Track
