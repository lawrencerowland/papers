import Detours.Survey
import Detours.Area

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Water.Last Real
namespace Ridge

open Water.Wrap
variable {w : ℝ → ℝ} {x y δ d : ℝ} {p : Plane}

theorem unturned (hx : |x| ≤ 3/16) (hy : y ∈ Ioc (0:ℝ) (1/128)) :
    wrap.map (y,x) = (y,x) := by
  apply atBand_fix (h := 0)
  apply Last.fixed
  let z : ℂ := xy.symm (y,x)
  have he : z.re = y := rfl
  have he' : z.im = x := rfl
  have ha := Hills.norm_formula z
  rw [he,he'] at ha
  change ‖z‖ ≤ 69/200
  have hi := abs_le.mp hx
  nlinarith [hy.1,hy.2,hi.1,hi.2]

theorem trapped (hy : y ∈ Ioc (0:ℝ) (1/128)) (hd : δ < 400*smoothTransition (y/2))
    (hg : 400 - δ ≤ base w (x,y)) : |x - centre w y| < 1/16 := by
  apply bump_in
  intro h
  change 400 - δ ≤ raw (w y) (x,y) at hg
  unfold centre at h
  rw [right_side _ _ hy.1.le,h,mul_zero,add_zero] at hg
  have hi : y ∈ strip := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hh := hg.trans (mul_le_of_le_one_left (foot_nonneg hi) (smoothTransition.le_one _))
  rw [foot,smoothTransition.zero_of_nonpos (by linarith [hy.1] : -y ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith [hy.1] : -y-1 ≤ 0)] at hh
  linarith

theorem gate (hp : p ∈ dry (land w) (400-δ)) (hy : y ∈ Ioc (0:ℝ) (1/128))
    (hd : δ < 400*smoothTransition (y/2)) (he : (wrap.map p).1 = y) :
    |p.2 - centre w y| < 1/16 := by
  let x := (wrap.map p).2
  have he' : wrap.map p = (y,x) := Prod.ext he rfl
  have hg := hp.2
  change 400 - δ ≤ base w (across.map (wrap.map p)) at hg
  rw [he'] at hg
  have hh := trapped (x := x) (w := w) hy hd hg
  have ha : |x| ≤ 3/16 := by
    unfold centre at hh
    linarith [abs_sub_abs_le_abs_sub x (east (w y) y),east_small (w y) (by linarith [hy.2] : y ≤ 1/2)]
  have hm := wrap.map.injective (he'.trans (unturned ha hy).symm)
  rw [hm]
  exact hh

/-- Rows are listed in decreasing order. Each row forces a gate on a dry path,
and consecutive gates are separated by at least 1/8 km. -/
structure Gates (w : ℝ → ℝ) (δ : ℝ) (u : ℕ → ℝ) (n : ℕ) : Prop where
  on : ∀ i ≤ n, u i ∈ Ioc (0:ℝ) (1/128)
  low : ∀ i ≤ n, δ < 400*smoothTransition (u i/2)
  order : ∀ i < n, u (i+1) < u i
  apart : ∀ i < n, 1/4 ≤ |centre w (u (i+1)) - centre w (u i)|

variable {u : ℕ → ℝ} {n : ℕ}

theorem segment_cost (h : Gates w δ u n) (T : Trip (dry (land w) (400-δ)) P Q d)
    {e : ℝ} (he : 0 ≤ e) (halt : u 0 ≤ (wrap.map (T.go e)).1) :
    ∃ s ∈ Icc (0:ℝ) e, (wrap.map (T.go s)).1 = u n ∧ n/(8:ℝ) ≤ e-s := by
  let Y (t : ℝ) := (wrap.map (T.go t)).1
  have hc : Continuous Y := continuous_fst.comp (wrap.map.continuous.comp T.lipschitz.continuous)
  have h0 : Y 0 = -1 := by simp only [Y,T.start,wrap.left,P]
  have hi (i : ℕ) (hi : i ≤ n) :
      ∃ s ∈ Icc (0:ℝ) e, Y s = u i ∧ (i:ℝ)/8 ≤ e-s := by
    induction i with
    | zero =>
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc he hc.continuousOn
        (show u 0 ∈ Icc (Y 0) (Y e) from ⟨by linarith [(h.on _ hi).1],halt⟩)
      exact ⟨s,hs,he,by push_cast; linarith [hs.2]⟩
    | succ i ih =>
      have hl : i < n := hi
      obtain ⟨s,hs,he,ht⟩ := ih hl.le
      obtain ⟨t,hu,hv⟩ := intermediate_value_Icc hs.1 hc.continuousOn
        (show u (i+1) ∈ Icc (Y 0) (Y s) from
          ⟨by linarith [(h.on _ hi).1],(h.order i hl).le.trans_eq he.symm⟩)
      have hx := gate (T.inside s) (h.on i hl.le) (h.low i hl.le) he
      have hy := gate (T.inside t) (h.on (i+1) hi) (h.low (i+1) hi) hv
      have hstep := T.speed t s hu.2
      unfold span at hstep
      have hj := h.apart i hl
      rw [abs_lt] at hx hy
      have hb : 1/8 ≤ s-t := by
        have hz := abs_nonneg ((T.go t).1-(T.go s).1)
        rcases le_abs.mp hj with h'|h' <;>
          linarith [le_abs_self ((T.go t).2-(T.go s).2),neg_le_abs ((T.go t).2-(T.go s).2)]
      exact ⟨t,⟨hu.1,hu.2.trans hs.2⟩,hv,by push_cast;linarith⟩
  exact hi n le_rfl

theorem cost (h : Gates w δ u n) (T : Trip (dry (land w) (400-δ)) P Q d) :
    n / (8:ℝ) ≤ d := by
  have he : u 0 ≤ (wrap.map (T.go d)).1 := by
    rw [T.stop,wrap.right]
    exact (h.on 0 (Nat.zero_le n)).2.trans (by norm_num [Q])
  obtain ⟨s,hs,_,hh⟩ := segment_cost h T T.nonneg he
  linarith [hs.1]

theorem charge (hw : Works w) (hd : 0 < δ) (h : Gates w δ u n) :
    n/(8:ℝ) ≤ L (land w) δ := by
  have htrip := (attained (valid_land hw) hd).1
  rw [summit_pass hw] at htrip
  exact cost h htrip.some

end Ridge
end Detours
