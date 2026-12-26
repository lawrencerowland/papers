import Water.TwoSigned

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! A single mark at zero on the remaining line. Its reading is
useful whenever one of the signed pairs has a reflection ambiguity. -/

def centreMark (j : ℝ) : Plane := (j⁻¹,0)

theorem read_zero (hj : 128 ≤ j) (hu : |unitShift j u| < 1)
    (ht : landscape u (centreMark j) = landscape v (centreMark j)) :
    unitShift j u = unitShift j v ∨ unitShift j u + unitShift j v = 0 := by
  have h := one_offset (b:=0) (u:=u) (v:=v) hj (by norm_num)
    (by simpa using hu) (by simpa [centreMark] using ht)
  simpa using h

theorem fifth_reflection (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (he : u < v)
    (hi : |i-k| ≤ d) (hi' : k-d < i)
    (hx : unitShift i u = unitShift i v)
    (hs : |centreSum k u v - 2| ≤ 6400*d) (hs' : centreSum k u v ≤ 2-3600*d)
    (ht : landscape u (centreMark (k-d)) = landscape v (centreMark (k-d))) : False := by
  have hp := hg.pos
  have hl : |k-d-k| ≤ d := by rw [abs_le];constructor <;> linarith
  have ha := abs_le.mp (around_sum hg hu hv hl)
  have hb : |unitShift (k-d) u-unitShift (k-d) v| ≤ 800*d := by
    have h₁ := abs_le.mp (hg.step hi hu)
    have h₂ := abs_le.mp (hg.step hi hv)
    have h₃ := abs_le.mp (hg.step hl hu)
    have h₄ := abs_le.mp (hg.step hl hv)
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]
  have hc : |unitShift (k-d) u| < 1 := by
    have h : |unitShift (k-d) u+unitShift (k-d) v| ≤ 2-3200*d := by
      change centreSum (k-d) u v ≤ _
      linarith [ha.1]
    rw [abs_lt]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    obtain ⟨h₃,h₄⟩ := abs_le.mp hb
    constructor <;> linarith
  rcases read_zero (hg.near hl) hc ht with hh|hh
  · exact one_missing hg hu hv he hl hi hi' hh hx hs
  have hz : centreSum (k-d) u v = 0 := by rw [centreSum,hh,abs_zero]
  linarith [ha.2,(abs_le.mp hs).1,hg.tiny]

theorem fifth_match (hg : FineGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (he : u < v)
    (hx : unitShift k u = unitShift k v)
    (hy : unitShift (k+d) u = unitShift (k+d) v)
    (ht : landscape u (centreMark (k-d)) = landscape v (centreMark (k-d))) : False := by
  have hp := hg.pos
  rcases lt_or_ge u 99 with h|h
  · have hl : |k-d-k| ≤ d := by rw [abs_le];constructor <;> linarith
    have hc : |unitShift (k-d) u| < 1 := by linarith [slow_bound hg.toStripGrid hl h.le,hg.tiny]
    have hz : (unitShift (k-d) u)^2 = (unitShift (k-d) v)^2 := by
      rcases read_zero (hg.near hl) hc ht with heq|heq
      · rw [heq]
      rw [show unitShift (k-d) u = -unitShift (k-d) v by linarith,neg_sq]
    have hd : d ∈ Ioo (0:ℝ) (1/40) := ⟨hp,by linarith [hg.tiny]⟩
    have h₀ : sameAt d k u v :=
      ⟨congrArg (· ^ 2) hx,congrArg (· ^ 2) hy,hz⟩
    rcases le_total v 99 with H|H
    · exact slow_unique hg.toGrid hd hu.1 H he h₀
    exact unlike hg.toGrid hd h H h₀
  have hs := h.trans he.le
  have hk : 128 ≤ k := by linarith [hg.big]
  have hk' : 128 ≤ k+d := by linarith
  rw [fast_site hk h,fast_site hk hs] at hx
  rw [fast_site hk' h,fast_site hk' hs] at hy
  exact signed_pair hg ⟨h,hu.2⟩ ⟨hs,hv.2⟩ he hx hy

end Water.Track
