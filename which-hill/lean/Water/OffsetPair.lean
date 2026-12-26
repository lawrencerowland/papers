import Water.FullPhase

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! On one row take the two heights at offsets ±b. In units of the
half-width, |shift| < 1+b makes at least one observation informative.
An ambiguity about the signed shift then forces reflection in a mark. -/

def wings (i b : ℝ) : Finset Plane := {(i⁻¹,b/16), (i⁻¹,-b/16)}

def equivalentAt (A : Finset Plane) (u v : ℝ) :=
  ∀ p ∈ A, landscape u p = landscape v p

theorem equivalentAt.shrink {A B : Finset Plane} (h : equivalentAt A u v)
    (hs : B ⊆ A) : equivalentAt B u v := fun p hp => h p (hs hp)

theorem one_offset (hi : 128 ≤ i) (hb : |b| ≤ 1)
    (hs : |b-unitShift i u| < 1)
    (he : landscape u (i⁻¹,b/16) = landscape v (i⁻¹,b/16)) :
    unitShift i u = unitShift i v ∨ unitShift i u + unitShift i v = 2*b := by
  have hp : |b/16| ≤ 1/8 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
    linarith
  rw [height_near u hi hp,height_near v hi hp] at he
  have hx : 0 < extra i⁻¹ := extra_pos
    ⟨inv_pos.mpr (by linarith),(inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)⟩
  have hl := mul_left_cancel₀ hx.ne' (add_left_cancel he)
  have ha : |b/16-location u i⁻¹| < 1/16 := by
    rw [unitShift,abs_lt] at hs
    rw [abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  have hw : |b/16-location v i⁻¹| < 1/16 := bump_in (by
    rw [← hl]
    exact (Echo.positive_bump ha).ne')
  have hi' (x : ℝ) (h : |x| < 1/16) : 1-256*x^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by nlinarith [sq_abs x,abs_nonneg x],by nlinarith⟩
  have hz := step_strict.injOn (hi' _ ha) (hi' _ hw) hl
  have ho : (unitShift i u - unitShift i v)*(unitShift i u + unitShift i v-2*b) = 0 := by
    unfold unitShift
    linarith
  simpa only [mul_eq_zero,sub_eq_zero] using ho

theorem fork (hi : 128 ≤ i) (hb : b ∈ Ioo (0:ℝ) 1) (hs : |unitShift i u| < 1+b)
    (he : equivalentAt (wings i b) u v) :
    unitShift i u = unitShift i v ∨ |unitShift i u + unitShift i v| = 2*b := by
  have h := hb.1
  have h' := hb.2
  have ht := abs_lt.mp hs
  rcases le_or_gt 0 (unitShift i u) with hj|hj
  · have ha : |b-unitShift i u| < 1 := abs_lt.mpr ⟨by linarith [ht.2],by linarith⟩
    rcases one_offset hi (by rw [abs_of_pos h];exact h'.le) ha
        (he _ (by simp [wings])) with hl|hl
    · exact Or.inl hl
    exact Or.inr (by rw [hl,abs_of_pos (by positivity)])
  have ha : |-b-unitShift i u| < 1 := abs_lt.mpr ⟨by linarith,by linarith [ht.1]⟩
  rcases one_offset hi (by rw [abs_neg,abs_of_pos h];exact h'.le) ha
      (he _ (by simp [wings])) with hl|hl
  · exact Or.inl hl
  exact Or.inr (by rw [hl,mul_neg,abs_neg,abs_of_pos (by positivity)])

theorem wings_ok (hi : max 128 r⁻¹ < i) (hr : 0 < r) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∀ q ∈ wings i b, q ∈ frame ∧ q.1 ∈ Ioo 0 r := by
  have h := line_position hr hi
  have ht := h.2
  simp [frame] at ht
  intro q hq
  simp only [wings,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl
  · exact ⟨⟨⟨ht.1,by dsimp;linarith [hb.1,hb.2]⟩,⟨ht.2,by dsimp;linarith [hb.1,hb.2]⟩⟩,h.1⟩
  exact ⟨⟨⟨ht.1,by dsimp;linarith [hb.1,hb.2]⟩,⟨ht.2,by dsimp;linarith [hb.1,hb.2]⟩⟩,h.1⟩

end Water.Track
