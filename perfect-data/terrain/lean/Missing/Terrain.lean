import Missing.Coordinates

/-! A globally smooth terrain. It agrees with the fixed background
locally outside the two charts, including on their boundaries. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

namespace Patch
variable (J : Patch) (P : Plan E)

def adjust (q : Plane) := J.excess P (q.1^2) q.2
theorem adjust_smooth : ContDiff ℝ ∞ (J.adjust P) :=
  (J.excess_smooth P).comp ((contDiff_fst.pow 2).prodMk contDiff_snd)

theorem adjust_off {q : Plane} (h : q ∉ P.zone) : J.adjust P q = 0 := by
  change ¬ (q.1^2 ≤ 1+2*P.A₀ ∧ |q.2| ≤ 3) at h
  apply J.excess_zero
  exact (not_and_or.mp h).imp le_of_not_ge le_of_not_ge

end Patch

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

def land (p : Plane) :=
  P.raw p + W.firstPatch.adjust P (P.nearXY p) + W.secondPatch.adjust P (P.farXY p)

def hill (p : Plane) := taper p.1*taper p.2*P.Φ (W.land p)

theorem land_smooth : ContDiff ℝ ∞ W.land :=
  (P.raw_smooth.add ((W.firstPatch.adjust_smooth P).comp P.near_smooth)).add
    ((W.secondPatch.adjust_smooth P).comp P.far_smooth)

theorem hill_smooth : ContDiff ℝ ∞ W.hill :=
  ((taper_smooth.comp contDiff_fst).mul (taper_smooth.comp contDiff_snd)).mul
    (P.Φ_smooth.comp W.land_smooth)

theorem outside (hc : p ∉ central) (hr : p ∉ remote) :
    W.hill =ᶠ[𝓝 p] P.fixed := by
  have hn : P.nearXY p ∉ P.zone := fun h => hc (P.near_zone h)
  have hf : P.farXY p ∉ P.zone := fun h => hr (P.far_zone h)
  filter_upwards [P.near_smooth.continuous.continuousAt
    (P.zone_closed.isOpen_compl.mem_nhds hn),P.far_smooth.continuous.continuousAt
    (P.zone_closed.isOpen_compl.mem_nhds hf)] with q h₁ h₂
  rw [hill,land,W.firstPatch.adjust_off P h₁,W.secondPatch.adjust_off P h₂,add_zero,
    add_zero,Plan.fixed]

theorem central_eq (hp : p ∈ central) :
    W.hill p = P.Φ (W.firstPatch.height P (P.nearXY p).1 (P.nearXY p).2) := by
  obtain ⟨hx,hy⟩ := central_small hp
  have hr : P.farXY p ∉ P.zone := fun h => separate hp (P.far_zone h)
  rw [hill,taper_full (by linarith : |p.1| ≤ 8/5),taper_full (by linarith : |p.2| ≤ 8/5),
    one_mul,one_mul,land,W.secondPatch.adjust_off P hr,add_zero,Plan.raw,P.U_near hx.le,
    track_near hx.le,sub_zero,sub_eq_add_neg]
  rfl

theorem remote_eq (hp : p ∈ remote) :
    W.hill p = P.Φ (W.secondPatch.height P (P.farXY p).1 (P.farXY p).2) := by
  obtain ⟨hx,hy⟩ := remote_small hp
  have hc : P.nearXY p ∉ P.zone := fun h => separate (P.near_zone h) hp
  rw [hill,taper_full hx.le,taper_full (by linarith : |p.2| ≤ 8/5),one_mul,one_mul,
    land,W.firstPatch.adjust_off P hc,add_zero,Plan.raw,P.U_far hp.1.1.le,
    track_far hp.1.1.le,sub_zero,Patch.height,Patch.adjust]
  have he : P.D₀ * (3/2-p.1)-(P.D₀*p.2)^2 =
      (P.farXY p).1^2 + W.secondPatch.H (P.farXY p).2 := by
    change _ = (P.D₀*p.2)^2 + (P.D₀*(3/2-p.1)-2*(P.D₀*p.2)^2)
    ring
  rw [he]

theorem first_core (hp : p ∈ central) (hu : (P.D₀*p.1)^2 ≤ 1) :
    W.hill p = P.Φ ((P.D₀*p.1)^2 + W.R (P.D₀*p.2)) := by
  rw [W.central_eq hp,W.firstPatch.core P (u := (P.nearXY p).1) hu]
  rfl

theorem second_core (hp : p ∈ remote) (hu : (P.D₀*p.2)^2 ≤ 1) :
    W.hill p = P.Φ ((P.D₀*p.2)^2 + W.T (P.farXY p).2) := by
  rw [W.remote_eq hp,W.secondPatch.core P (u := (P.farXY p).1) hu]
  rfl

theorem positive (hp : p ∈ Sard.inner) : 0 < W.hill p :=
  mul_pos (mul_pos (tape_pos hp.1) (tape_pos hp.2)) (P.Φ_pos _)

theorem rim (_hp : p ∈ frame) (hi : p ∉ Sard.inner) : W.hill p = 0 := by
  have h : 2 ≤ |p.1| ∨ 2 ≤ |p.2| := by
    by_contra! hn
    exact hi ⟨abs_lt.mp hn.1,abs_lt.mp hn.2⟩
  rcases h with h|h
  · rw [hill,tape_off h,zero_mul,zero_mul]
  rw [hill,tape_off h,mul_zero,zero_mul]

theorem ridge (hx : |x| = 1) :
    W.hill (x,track x) = 800 ∧ W.hill =ᶠ[𝓝 (x,track x)] P.fixed := by
  have hc : (x,track x) ∉ central := fun h =>
    (by linarith : ¬ |x| < 1/4) (central_small h).1
  have hr : (x,track x) ∉ remote := fun h =>
    (by linarith [(abs_le.mp hx.le).2] : ¬ 5/4 < x) h.1.1
  have he := W.outside hc hr
  refine ⟨?_,he⟩
  rw [he.eq_of_nhds]
  change taper x * taper (track x) * P.Φ (P.U x - (P.D₀*(track x-track x))^2) = 800
  rw [taper_full (by linarith : |x| ≤ 8/5),
    taper_full ((track_abs x).trans (by norm_num)),Plan.U,hx,P.side_top]
  simp [P.Φ_top]

theorem fixed_bound (P : Plan E) (p : Plane) : P.fixed p ≤ 800 := by
  have ht : taper p.1 * taper p.2 ≤ 1 :=
    mul_le_one₀ (tape_le _) (taper_nonneg _) (tape_le _)
  apply (mul_le_of_le_one_left (P.Φ_pos _).le ht).trans
  rw [← P.Φ_top]
  exact P.Φ_strict.monotone ((sub_le_self _ (sq_nonneg _)).trans (P.U_bound _))

end Cut

end Missing
