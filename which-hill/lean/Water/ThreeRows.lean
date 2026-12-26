import Water.OffsetPair

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! If any row is ambiguous, the two central signed shifts must
add to a value close to two in magnitude. With two other exact
matches that would contradict the chosen uniform bound. -/

theorem all_three_agree (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (he : u < v)
    (hx : unitShift k u = unitShift k v)
    (hy : unitShift (k+d) u = unitShift (k+d) v)
    (hz : unitShift (k-d) u = unitShift (k-d) v) : False := by
  have hd : d ∈ Ioo (0:ℝ) (1/40) := ⟨hg.pos,by linarith [hg.tiny]⟩
  have h0 : sameAt d k u v := ⟨congrArg (· ^ 2) hx,congrArg (· ^ 2) hy,congrArg (· ^ 2) hz⟩
  rcases le_or_gt v 99 with hl|hl
  · exact slow_unique hg.toGrid hd hu.1 hl he h0
  rcases lt_or_ge u 99 with h|h
  · exact unlike hg.toGrid hd h hl.le h0
  have eq (j : ℝ) (hj : 128 ≤ j) (hh : unitShift j u = unitShift j v) :
      wave j u = wave j v := by
    rwa [fast_site hj h,fast_site hj hl.le] at hh
  exact signed_three hg ⟨h,hu.2⟩ ⟨hl.le,hv.2⟩ he
    (eq _ (by linarith [hg.big]) hx)
    (eq _ (by linarith [hg.big,hg.pos]) hy)
    (eq _ (by linarith [hg.big,hg.tiny]) hz)

def centreSum (k u v : ℝ) := |unitShift k u + unitShift k v|

theorem around_sum (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (hi : |i-k| ≤ d) :
    |centreSum k u v - centreSum i u v| ≤ 400*d := by
  apply (abs_abs_sub_abs_le _ _).trans
  rw [abs_le]
  have h₁ := abs_le.mp (hg.step hi hu)
  have h₂ := abs_le.mp (hg.step hi hv)
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem first_close (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (hi : |i-k| ≤ d)
    (hx : unitShift i u = unitShift i v)
    (ht : |centreSum k u v-2| ≤ 6400*d) :
    |(|unitShift k u|-1)| ≤ 3400*d := by
  have hw : |2*|unitShift k u| - centreSum k u v| ≤ 400*d := by
    rw [← abs_of_pos (show (0:ℝ)<2 by norm_num),← abs_mul]
    apply (abs_abs_sub_abs_le _ _).trans
    rw [abs_le]
    have h₁ := abs_le.mp (hg.step hi hu)
    have h₂ := abs_le.mp (hg.step hi hv)
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  rw [abs_le] at hw ht ⊢
  constructor <;> linarith [ht.1,ht.2,hw.1,hw.2]

theorem one_missing (hg : StripGrid k d) (hu : u ∈ Icc (97:ℝ) 100)
    (hv : v ∈ Icc (97:ℝ) 100) (he : u < v)
    (hi : |i-k| ≤ d) (hj : |j-k| ≤ d) (hij : i < j)
    (hx : unitShift i u = unitShift i v) (hy : unitShift j u = unitShift j v)
    (ht : |centreSum k u v-2| ≤ 6400*d) : False := by
  have h := first_close hg hu hv hi hx ht
  have ha : 99 ≤ u := by
    by_contra! hn
    rw [slow_zero hg.toGrid hn.le,abs_zero,zero_sub,abs_neg,abs_one] at h
    linarith [hg.tiny]
  have hb := ha.trans he.le
  have h₁ : u ∈ Icc (99:ℝ) 100 := ⟨ha,hu.2⟩
  have h₂ : v ∈ Icc (99:ℝ) 100 := ⟨hb,hv.2⟩
  have hj' : j-i ≤ 2*d := by linarith [(abs_le.mp hi).1,(abs_le.mp hj).2]
  rw [fast_site (hg.near hi) ha,fast_site (hg.near hi) hb] at hx
  rw [fast_site (hg.near hj) ha,fast_site (hg.near hj) hb] at hy
  have hc : |across i u| ≤ 400*(j-i) := fast_pair h₁ h₂ he
    ⟨sub_pos.mpr hij,by linarith [hg.tiny]⟩ hx (by rw [show i+(j-i) = j by ring]; exact hy)
  have hd := (abs_sub_abs_le_abs_sub (across k u) (across i u))
  rw [abs_sub_comm (across k u)] at hd
  have hf := hd.trans (moving_across h₁ hi)
  rw [fast_site (by linarith [hg.big]) ha] at h
  change |(|wave k u|-1)| ≤ 3400*d at h
  linarith [hg.free u h₁,hg.pos]

end Water.Track
