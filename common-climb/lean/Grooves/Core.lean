import Grooves.Band

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

def mean (f g : Plane → ℝ) (p : Plane) : ℝ := (f p + g p)/2

/-- Data at specified levels of the deformed radius. No path cost hypothesised. -/
structure Core (f g : Plane → ℝ) (L η : ℝ) where
  s : Plane → ℝ
  cont : Continuous s
  R : ℝ
  radius : L*R = L-800-4*η
  Rlt : R < 1
  start : s P = 0
  separator : ∀ p : Plane, p.1 = 0 → 1 ≤ s p
  at_R : ∀ p, s p = R → 800-η ≤ mean f g p
  κ : ℝ
  nonneg : 0 ≤ κ
  small : κ*R^2 ≤ η/2
  n : ℕ
  h : ℝ
  amplitude : L*R-η/2 ≤ 2*n*h
  rim : ℕ → ℝ
  pit : ℕ → ℝ
  first : 0 ≤ rim 0
  last : rim n ∈ Icc (0:ℝ) R
  order : ∀ i < n, rim i ≤ pit i ∧ pit i ≤ rim (i+1)
  high : ∀ i ≤ n, ∀ p, s p = rim i → mean f g p = 800-κ*(rim i)^2
  low : ∀ i < n, ∀ p, s p = pit i → mean f g p = 800-κ*(pit i)^2-h

variable {f g : Plane → ℝ} {γ : ℝ → Plane} {w : ℝ → ℝ}
    {a b c L η : ℝ}

theorem Core.cross (C : Core f g L η) (hg : Continuous γ) (hab : a ≤ b)
    (hw : Charge (f ∘ γ) (g ∘ γ) w a b) (ha : γ a = P) (hb : C.s (γ b) = C.R) :
    L*C.R-η ≤ w b-w a := by
  let K (i : ℕ) := 2*i*C.h - C.κ*(C.rim i)^2
  have hx := C.cont.comp hg
  have h0 : C.s (γ a) ≤ C.rim 0 := by rw [ha,C.start];exact C.first
  have hp (i : ℕ) (hi : i ≤ C.n) : 0 ≤ C.rim i := by
    induction i with
    | zero => exact C.first
    | succ i ih => exact (ih (by omega)).trans ((C.order i hi).1.trans (C.order i hi).2)
  have h : K C.n-K 0 ≤ w b-w a := by
    apply slices (n:=C.n) hx hab hw.mono C.rim K h0 (C.last.2.trans_eq hb.symm)
      (fun i hi => (C.order i hi).1.trans (C.order i hi).2)
    intro i hi u v hu huv hv eu ev
    obtain ⟨t,ht,et⟩ := intermediate_value_Icc huv hx.continuousOn
      (show C.pit i ∈ Icc ((C.s ∘ γ) u) ((C.s ∘ γ) v) from
        ⟨eu.trans_le (C.order i hi).1,(C.order i hi).2.trans_eq ev.symm⟩)
    have h₁ := (abs_le.mp (hw.mean hu ht.1 (ht.2.trans hv))).1
    have h₂ := (abs_le.mp (hw.mean (hu.trans ht.1) ht.2 hv)).2
    change -(w t-w u) ≤ mean f g (γ t) - mean f g (γ u) at h₁
    change mean f g (γ v)-mean f g (γ t) ≤ w v-w t at h₂
    rw [C.low i hi _ et,C.high i hi.le _ eu] at h₁
    rw [C.high _ hi _ ev,C.low i hi _ et] at h₂
    have hm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hp i hi.le) (C.order i hi).1 2) C.nonneg
    rw [Nat.succ_eq_add_one] at h₂
    unfold K
    push_cast
    linarith
  have hb' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ C.last.1 C.last.2 2)
    C.nonneg).trans C.small
  unfold K at h
  push_cast at h
  linarith [C.amplitude,mul_nonneg C.nonneg (sq_nonneg (C.rim 0))]


/-- All data here are pointwise. In particular no cost condition is imposed
    on any route. V is the uncut band height and B is the train of tents. -/
structure Link (f g : Plane → ℝ) (η : ℝ) (s : Plane → ℝ) (R : ℝ) where
  c : ℝ
  e : ℝ
  V : Plane → ℝ
  cont : Continuous V
  H : ℝ → ℝ
  mono : AntitoneOn H band
  low : ∀ x ∈ band, H x ∈ Icc 400 (400+η)
  B : ℝ → ℝ
  pulses : Train B c η
  start : ∀ p ∈ frame, s p = R → V p + c*X p ≤ 3*η
  stop : ∀ p ∈ frame, p.1 = 0 → mean f g p ≤ V p
  ceiling : ∀ p ∈ frame, 3*η ≤ V p + c*X p → mean f g p ≤ V p
  data : ∀ p ∈ frame, 3*η ≤ V p + c*X p → Reading f g B H e p

/-- The part after the central disc. A late entry to the high band has
    already spent the missing price in lost mean elevation. -/
theorem crossing {s : Plane → ℝ} {R : ℝ} (he : 0 < η) (J : Link f g η s R)
    (hg : Continuous γ) (hab : a ≤ b) (hbox : ∀ t, γ t ∈ frame)
    (hw : Charge (f ∘ γ) (g ∘ γ) w a b)
    (ha : s (γ a) = R) (hb : (γ b).1 = 0)
    (hh : 800-η ≤ mean f g (γ a)) : 800-6*η ≤ w b-w a := by
  let Z (t : ℝ) := J.V (γ t) + J.c*X (γ t)
  have hz : Continuous Z :=
    (J.cont.comp hg).add (continuous_const.mul hg.fst.abs.neg)
  have hx : X (γ b) = 0 := by rw [X,hb,abs_zero,neg_zero]
  by_cases hl : Z b ≤ 3*η
  · have dm := (abs_le.mp (hw.mean le_rfl hab le_rfl)).1
    change -(w b-w a) ≤ mean f g (γ b)-mean f g (γ a) at dm
    unfold Z at hl
    rw [hx] at hl
    linarith [J.stop _ (hbox b) hb]
  have hk : IsCompact {t ∈ Icc a b | Z t = 3*η} := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hz.continuousOn continuousOn_const) (fun _ h => h.1)
  obtain ⟨t,⟨ht,et⟩,hlast⟩ := hk.exists_isGreatest
    (intermediate_value_Icc hab hz.continuousOn (show 3*η ∈ Icc (Z a) (Z b) from
        ⟨J.start _ (hbox a) ha,le_of_not_ge hl⟩))
  have active (u) (hu : u ∈ Icc t b) : 3*η ≤ Z u := by
    by_contra! hn
    obtain ⟨v,hv,ev⟩ := intermediate_value_Icc hu.2 hz.continuousOn
      (show 3*η ∈ Icc (Z u) (Z b) from ⟨hn.le,le_of_not_ge hl⟩)
    have hv' := hlast ⟨⟨(ht.1.trans hu.1).trans hv.1,hv.2⟩,ev⟩
    have eu := le_antisymm hv.1 (hv'.trans hu.1)
    exact hn.ne (eu ▸ ev)
  have hu := across J.pulses hg ht.2 (hw.restrict ht.1 le_rfl)
    (fun u h => J.data _ (hbox u) (active u h)) J.mono J.low hx
  have hd := (abs_le.mp (hw.mean le_rfl ht.1 ht.2)).1
  change -(w t-w a) ≤ mean f g (γ t)-mean f g (γ a) at hd
  have hc := J.ceiling _ (hbox t) et.ge
  unfold Z at et
  linarith

end Sharp
end Grooves
