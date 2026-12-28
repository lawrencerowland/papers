import Grooves.Survey
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

def Down (f : Plane → ℝ) (p q : Plane) :=
  ∀ N, ∃ d, legible N f p q d (f p-f q)

namespace Down
variable {p q r : Plane} {f : Plane → ℝ} {a b : ℝ} {γ : ℝ → Plane}

theorem arc (hs : ContDiff ℝ ∞ γ) (hi : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frame)
    (h₀ : γ 0 = p) (h₁ : γ 1 = q)
    (hm : AntitoneOn (f ∘ γ) (Icc (0:ℝ) 1)) : Down f p q :=
  fun N => smooth_arc N hs hi h₀ h₁ hm

theorem refl (hp : p ∈ frame) : Down f p p :=
  arc (γ:=fun _ => p) (by fun_prop) (fun _ _ => hp) rfl rfl (fun _ _ _ _ _ => le_rfl)

theorem trans (h : Down f p q) (k : Down f q r) : Down f p r := by
  intro N
  obtain ⟨d,hd⟩ := h N
  obtain ⟨e,he⟩ := k N
  exact ⟨d+e,by simpa only [sub_add_sub_cancel] using hd.join he⟩

theorem segment (hs : ContDiff ℝ ∞ γ) (ha : a ≤ b) (hi : ∀ t ∈ Icc a b, γ t ∈ frame)
    (hm : AntitoneOn (f ∘ γ) (Icc a b)) : Down f (γ a) (γ b) := by
  let t := fun u : ℝ => a+(b-a)*u
  have ht : Monotone t := monotone_const.add (monotone_id.const_mul (sub_nonneg.mpr ha))
  have h₀ : t 0 = a := by simp [t]
  have h₁ : t 1 = b := by simp [t]
  have hub (u) (hu : u ∈ Icc (0:ℝ) 1) : t u ∈ Icc a b :=
    ⟨h₀.symm.trans_le (ht hu.1),(ht hu.2).trans_eq h₁⟩
  apply arc (γ:=γ ∘ t) (hs.comp (by unfold t;fun_prop)) (fun _ h => hi _ (hub _ h))
    (by rw [Function.comp_apply,h₀]) (by rw [Function.comp_apply,h₁])
  exact fun _ h _ k hk => hm (hub _ h) (hub _ k) (ht hk)

theorem flip (h : Down (turn f) p q) : Down f (-p) (-q) := by
  intro N
  obtain ⟨d,T,hT⟩ := h N
  let U : Journey N (-p) (-q) d := {
    go t := -T.go t
    nonneg := T.nonneg
    start := congrArg Neg.neg T.start
    stop := congrArg Neg.neg T.stop
    inside _ := box_neg (T.inside _)
    speed := by
      intro u v hv
      change N.norm (-_ - -_) (-_ - -_) ≤ _
      rw [neg_sub_neg,neg_sub_neg]
      exact (N.step_comm _ _).trans_le (T.speed u v hv) }
  exact ⟨d,U,hT⟩

end Down

namespace Dome
variable {s : Spec} (D : Dome s) {x y u v i : ℝ} {p q : Plane} {f : Plane → ℝ}

def place (i : ℝ) (p : Plane) : Plane := (p.1-1,i*p.2-1)

@[fun_prop] theorem place_smooth (i : ℝ) : ContDiff ℝ ∞ (place i) := by unfold place;fun_prop

theorem west_place (i : ℝ) (p : Plane) : west (place i p) = orient i p := by
  simp [west,place,orient]
theorem place_west (hi : |i| = 1) (p : Plane) : place i (orient i (west p)) = p := by
  simp [west,place,orient,← mul_assoc,orient_sq hi]

theorem place_box (hi : |i| = 1) (h : rho p ≤ s.R) : place i p ∈ frame := by
  have hx := abs_le.mp ((rho_x p).trans (h.trans s.Rs.le))
  have hy := abs_le.mp ((orient_abs hi p.2).trans_le ((rho_y p).trans (h.trans s.Rs.le)))
  exact Climb.on_frame ⟨by linarith [hx.1],by linarith [hx.2]⟩ ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem place_eq (hi : |i| = 1) (hf : D.Faces i f) (h : rho p ≤ s.R) :
    f (place i p) = D.F p := by
  have hw : distW (place i p) ≤ s.R := by rw [distW,west_place,oriented_rho hi];exact h
  rw [hf _ (left_of_core hw).le,D.side_core hi hw,west_place,orient_inv hi]

theorem place_arc (hi : |i| = 1) (hf : D.Faces i f) (ha : InsideArc D.F s.R p q) :
    Down f (place i p) (place i q) := by
  obtain ⟨γ,hs,h₀,h₁,hr,hm⟩ := ha
  apply Down.arc ((place_smooth i).comp hs) (fun _ h => place_box hi (hr _ h))
    (by rw [Function.comp_apply,h₀]) (by rw [Function.comp_apply,h₁])
  intro u hu v hv h
  simp only [Function.comp_apply,D.place_eq hi hf (hr _ hu),D.place_eq hi hf (hr _ hv)]
  exact hm hu hv h

theorem place_walk (hi : |i| = 1) (hf : D.Faces i f) (ha : InsidePath D.F s.R 0 q) :
    Down f (place i 0) (place i q) := by
  induction ha with
  | refl => exact Down.refl (place_box hi (s:=s) (rho_origin.trans_le s.Rp.le))
  | tail _ h ih => exact ih.trans (D.place_arc hi hf h)

theorem leave_peak (hi : |i| = 1) (hf : D.Faces i f) :
    Down f P (-1,s.R-1) := by
  let q : Plane := (0,i*s.R)
  have hq : rho q = s.R := by
    simp only [rho,q,zero_pow (show 2 ≠ 0 by decide),zero_add,Real.sqrt_sq_eq_abs,orient_abs hi,
      abs_of_pos s.Rp]
  have h := D.place_walk hi hf (D.exits _ hq)
  have eq : place i q = (-1,s.R-1) := by simp [q,place,← mul_assoc,orient_sq hi]
  have ep : place i 0 = P := by ext <;> norm_num [place,P]
  rwa [eq,ep] at h

end Dome

end Sharp
end Grooves
