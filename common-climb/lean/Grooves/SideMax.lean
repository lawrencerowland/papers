import Grooves.Improve
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Dome
variable {s : Spec} (D : Dome s) {x y u v i : ℝ} {p q : Plane}

theorem side_near (hi : |i| = 1) (hp : distW p ≤ s.R)
    (hm : IsLocalMax (D.side i) p) : p = P := by
  let q := orient i (west p)
  have hq : rho q ≤ s.R := by unfold q;rw [oriented_rho hi];exact hp
  have he : place i q = p := place_west hi p
  have hm' : IsLocalMax (D.side i ∘ place i) q := by
    rw [← he] at hm
    exact hm.comp_continuous (place_smooth i).continuous.continuousAt
  have hg : ∀ᶠ v in 𝓝 q, 402 < D.F v := D.smooth.continuous.continuousAt.eventually
    (lt_mem_nhds (show 402 < D.F q by linarith [D.raised _ hq]))
  have hc : IsLocalMax D.F q := by
    apply hm'.congr
    filter_upwards [hg] with t ht
    have hh : 402 ≤ D.F (orient i (west (place i t))) := by
      rw [west_place,orient_inv hi];exact ht.le
    have h₁ : D.side i (place i t) = D.F (orient i (west (place i t))) :=
      D.side_high i (place i t).1 (place i t).2 hh
    rw [west_place,orient_inv hi] at h₁
    exact h₁
  rw [D.peak q hq hc] at he
  rw [← he]
  ext <;> norm_num [place,P]

theorem side_active (hi : |i| = 1) (hx : x < 0) (hy : |y| < 2)
    (ha : s.T (x,y) ≠ 0) : ¬ IsLocalMax (D.side i) (x,y) := by
  intro hm
  have hw : |x| < 1 := s.active_x (show s.c*|x| ≤ s.V (x,y) by
    linarith [s.T_open ha,s.hp])
  rw [abs_of_neg hx] at hw
  let f : Plane → Plane := fun p => (-p.1,i*p.2)
  have he : f (-x,i*y) = (x,y) := by simp [f,← mul_assoc,orient_sq hi]
  have hm' : IsLocalMax (D.side i ∘ f) (-x,i*y) :=
    IsLocalMax.comp_continuous (by rw [he];exact hm) (by unfold f;fun_prop)
  apply s.belt_improves (show -x ∈ Ioo (0:ℝ) 1 from ⟨neg_pos.mpr hx,hw⟩)
    ((orient_abs hi y).trans_lt hy)
  apply hm'.congr
  have hN : ∀ᶠ p in 𝓝 (-x,i*y), s.T (f p) ≠ 0 :=
    ((s.T_smooth.continuous.comp (show Continuous f by unfold f;fun_prop)).continuousAt).eventually_ne (by rw [Function.comp_apply,he];exact ha)
  filter_upwards [hN] with p hp
  change D.side i (-p.1,i*p.2) = _
  rw [D.side_band hi (show s.T (-p.1,i*p.2) ≠ 0 from hp),← mul_assoc,orient_sq hi,one_mul,s.belt_even]

theorem collar_gain (hi : |i| = 1) (hp : s.R < distW q) (hr : distW q < distW p)
    (ha : s.spur p < s.spur q) (hb : s.belt (orient i p) < s.belt (orient i q)) :
    D.side i p < D.side i q := by
  apply s.layer_strict (s.belt_nn _ _) hb ha
  rcases lt_or_ge (distW p) 1 with h|h
  · left
    apply D.strict <;> rw [oriented_rho hi] <;> try rw [oriented_rho hi]
    · exact hp.le
    · exact hr
    exact hr.trans h
  right
  apply D.outside
  rw [oriented_rho hi]
  exact h

theorem horizontal_gain (hi : |i| = 1) (hr : s.R < distW (-u,y))
    (hu : |1-u| < |1-v|) (hb : s.belt (v,i*y) < s.belt (u,i*y)) :
    D.side i (-v,y) < D.side i (-u,y) := by
  have hd : |-u+1| < |-v+1| := by
    rwa [show -u+1 = 1-u by ring,show -v+1 = 1-v by ring]
  apply D.collar_gain hi hr _ (s.spur_across hd y)
  · change s.belt (-v,i*y) < s.belt (-u,i*y)
    rwa [s.belt_even,s.belt_even]
  apply rho_strict
  change (-u+1)^2+(y+1)^2 < (-v+1)^2+(y+1)^2
  nlinarith [sq_abs (-u+1),sq_abs (-v+1),abs_nonneg (-u+1)]

theorem side_horizontal (hi : |i| = 1) (hx : x ∈ Ioo (0:ℝ) 2) (hy : |y| < 2)
    (hd : s.R < distW (-x,y)) (ha : s.T (-x,y) = 0)
    (hm : IsLocalMax (D.side i) (-x,y)) : x = 1 := by
  have ht : Continuous (fun u : ℝ => (-u,y)) := by fun_prop
  have he : ∀ᶠ u in 𝓝 x, s.R < distW (-u,y) ∧ D.side i (-u,y) ≤ D.side i (-x,y) :=
    ((distW_cont.comp ht).continuousAt.eventually (lt_mem_nhds hd)).and (ht.continuousAt.eventually hm)
  rcases lt_trichotomy x 1 with h|h|h
  · have hz : s.B x*s.T (x,i*y) = 0 := by
      rw [T_orient hi,← s.T_even x y,ha,mul_zero]
    obtain ⟨t,ht₁,ht₂,⟨hh,hk⟩,hg⟩ := s.belt_gain ⟨hx.1,h⟩
      ((orient_abs hi y).trans_lt hy) hz he
    have hp : |1-t| < |1-x| := by
      rw [abs_of_pos (sub_pos.mpr ht₂),abs_of_pos (sub_pos.mpr h)];linarith
    exact ((D.horizontal_gain hi hh hp hg).not_ge hk).elim
  · exact h
  obtain ⟨t,ht₁,ht₂,hh,hk⟩ := pick_below h he
  have hp : |1-t| < |1-x| := by
    rw [abs_of_neg (sub_neg.mpr ht₁),abs_of_neg (sub_neg.mpr h)];linarith
  have hu : 1 ≤ |t| := by linarith [le_abs_self t]
  have hv : 1 ≤ |x| := by linarith [le_abs_self x]
  exfalso
  apply (D.horizontal_gain hi hh hp _).not_ge hk
  have hb (z : ℝ) (hz : 1 ≤ |z|) : s.belt (z,i*y) = s.H z*s.phi (i*y) := by
    rw [s.belt_exp,show s.B z = 0 from s.cuts.out _ hz,zero_mul,zero_mul,add_zero]
    rfl
  rw [hb _ hv,hb _ hu]
  apply mul_lt_mul_of_pos_right _ (s.phi_pos ((orient_abs hi y).trans_lt hy))
  exact s.H_down hu (by rw [abs_of_pos hx.1,abs_of_pos (by linarith : 0 < t)];exact ht₂)
    ((abs_of_pos hx.1).trans_le hx.2.le)

end Dome

end Sharp
end Grooves
