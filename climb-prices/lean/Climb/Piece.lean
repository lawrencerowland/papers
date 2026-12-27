import Climb.Journey
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

variable {e B C : ℝ}

/- The two gluing proofs adapt Trip.join and Descent.Can.join to N. -/
def Journey.join (T : Journey N p q d) (U : Journey N q z e) : Journey N p z (d+e) where
  go t := if t ≤ d then T.go t else U.go (t-d)
  nonneg := add_nonneg T.nonneg U.nonneg
  start := by rw [if_pos T.nonneg,T.start]
  stop := by
    split
    next h =>
      have he : e = 0 := by linarith [U.nonneg]
      subst e
      rw [add_zero,T.stop,← U.stop,U.start]
    rw [add_sub_cancel_left,U.stop]
  inside := by intro t;split;exact T.inside _;exact U.inside _
  speed := by
    intro x y h
    by_cases hy : y ≤ d
    · rw [if_pos hy,if_pos (h.trans hy)]
      exact T.speed x y h
    rw [if_neg hy]
    split
    next hx =>
      have h₁ := T.speed x d hx
      have h₂ := U.speed 0 (y-d) (by linarith)
      rw [T.stop] at h₁
      rw [U.start] at h₂
      exact (N.step_triangle _ q _).trans (by linarith)
    exact (U.speed _ _ (sub_le_sub_right h d)).trans (by linarith)

theorem legible.join (h : legible N f p q d B) (h' : legible N f q z e C) : legible N f p z (d+e) (B+C) := by
  obtain ⟨T,w,hb,hw⟩ := h
  obtain ⟨U,v,hc,hv⟩ := h'
  let c := fun x => if x ≤ d then w x else w d + (v (x-d) - v 0)
  refine ⟨T.join U,c,?_,?_⟩
  · unfold c
    rw [if_pos T.nonneg]
    split
    next h =>
      have h0 : e = 0 := by linarith [U.nonneg]
      subst e
      simp only [add_zero];linarith
    rw [add_sub_cancel_left]
    linarith
  intro s t hs hst ht
  simp only [c,Function.comp_apply,Journey.join]
  by_cases h : t ≤ d
  · rw [if_pos h,if_pos (hst.trans h),if_pos h,if_pos (hst.trans h)]
    exact hw s t hs hst h
  rw [if_neg h,if_neg h]
  by_cases h' : s ≤ d
  · rw [if_pos h',if_pos h']
    obtain ⟨h1,h2⟩ := hw s d hs h' le_rfl
    obtain ⟨h3,h4⟩ := hv 0 (t-d) le_rfl (by linarith) (by linarith)
    simp only [Function.comp_apply,T.stop,U.start] at h2 h4
    constructor <;> linarith
  rw [if_neg h',if_neg h']
  obtain ⟨h1,h2⟩ := hv (s-d) (t-d) (by linarith) (by linarith) (by linarith)
  simp only [Function.comp_apply] at h2
  constructor <;> linarith


theorem segment {γ : ℝ → Plane} (hd : 0 < d)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frame)
    (hs : ∀ s t, N.step (γ s) (γ t) ≤ d * |s-t|)
    (hb : Account (f ∘ γ) 0 1 b) :
    legible N f (γ 0) (γ 1) d b := by
  let w (x : ℝ) : ℝ := projIcc 0 1 zero_le_one (x/d)
  have hu (t) : w t ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one (t/d)).property
  have hm : Monotone w := fun s t h =>
    monotone_projIcc zero_le_one (div_le_div_of_nonneg_right h hd.le)
  refine ⟨⟨γ ∘ w,hd.le,?_,?_,fun t => hi _ (hu t),?_⟩,
    hb.pull hd.le (fun x _ => hu x) (hm.monotoneOn _)⟩
  · simp [Function.comp_apply,w,projIcc]
  · simp [Function.comp_apply,w,projIcc,div_self hd.ne']
  intro s t hst
  have hw := (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul (s/d) (t/d)
  rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,
    abs_of_pos hd,abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr hst)] at hw
  exact (hs (w s) (w t)).trans ((mul_le_mul_of_nonneg_left hw hd.le).trans_eq
    (mul_div_cancel₀ _ hd.ne'))

end Climb.Map
