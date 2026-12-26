import Water.ThreeSites

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Three fixed heights cannot identify the dial given only the
location of an actual change. The two preliminary heights themselves
are not asserted to coincide. The competing frames can both be blocked. -/

theorem three_can_miss :
    ∃ p ∈ frame, 0 < p.1 ∧ ∀ a b c : Plane,
      ∃ t s : ℝ, film t p ≠ reference p ∧ film s p ≠ reference p ∧
        film t a = film s a ∧ film t b = film s b ∧ film t c = film s c ∧
        Compass.index t ≠ Compass.index s ∧
        400 ∉ floors (film t) ∧ 400 ∉ floors (film s) := by
  obtain ⟨M,hM,hs⟩ := Survey.strong
  have hM' : 0 < M := by linarith
  obtain ⟨a,ha,h₀⟩ := Survey.time_bands 3 (inv_pos.mpr hM')
  let k := a⁻¹
  have hk : 1000000 ≤ k := hM.trans ((lt_inv_comm₀ ha.1 hM').mp ha.2).le
  obtain ⟨hp,D,hD,hp'⟩ := Survey.sign_of_change hk
  have hd (t : ℝ) (ht : a < t) (hu : Compass.index t ∈ Survey.zone)
      (hh : Compass.index t ∉ D) : film t (centreMark k) ≠ reference (centreMark k) := by
    have hx : (centreMark k).1 < t := by simpa [centreMark,k] using ht
    rw [Compass.full (p:=centreMark k) hx (ha.1.trans ht)]
    exact hp' _ hu hh
  refine ⟨_,hp,show 0 < k⁻¹ from inv_pos.mpr (by linarith),fun p q r => ?_⟩
  obtain ⟨b,c,hab,_,hc,hp₁,h₁⟩ := h₀ p.1
  obtain ⟨d,e,hbd,_,he,hq₁,h₂⟩ := h₁ q.1
  obtain ⟨x,y,hdx,hxy,hy,hr₁,h₃⟩ := h₂ r.1
  have hp₂ : Survey.stable x y p := hp₁.imp (fun h => by linarith) (fun h => by linarith)
  have hq₂ : Survey.stable x y q := hq₁.imp (fun h => by linarith) (fun h => by linarith)
  have hax : a ≤ x := by linarith
  obtain ⟨t,ht,s,hw,hu,hv,hu',hv',hne,ep,eq,er⟩ :=
    Survey.three_at_once (r:=r) hM hs (ha.1.trans_le hax) (by linarith : x ≤ M⁻¹)
      h₃ hD hp₂ hq₂ hr₁
  exact ⟨t,s,hd _ (hax.trans_lt ht.1) hu hu',hd _ (hax.trans_lt hw.1) hv hv',
    ep,eq,er,hne,Survey.blocked hu,Survey.blocked hv⟩

end Water.Track
