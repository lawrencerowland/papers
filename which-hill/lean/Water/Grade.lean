import Water.Land

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! A single strictly increasing smooth change of vertical scale fixes
the ends and assigns the two passes any prescribed heights. The rail
also stays high enough to hide the switches. -/

structure Grade (B : Board) where
  φ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ φ
  inc : StrictMono φ
  floor : φ 0 = 0
  summit : φ 800 = 800
  room : 4*(800-φ 400) ≤ 3*(800-φ (201+B.δ))

namespace Board

variable (B : Board) {a b : ℝ}

theorem grades (ha : 0 < a) (hab : a < b) (hb : b < 800) :
    ∃ G : Grade B, G.φ 200 = a ∧ G.φ (200+B.δ) = b := by
  let ε := min a (min (b-a) (800-b))/2000
  have he : 0 < ε := by unfold ε;have := sub_pos.mpr hab;have := sub_pos.mpr hb;positivity
  have h₁ : 2000*ε ≤ a := by unfold ε;linarith [min_le_left a (min (b-a) (800-b))]
  have h₂ : 2000*ε ≤ b-a := by
    unfold ε;linarith [min_le_right a (min (b-a) (800-b)), min_le_left (b-a) (800-b)]
  have h₃ : 2000*ε ≤ 800-b := by
    unfold ε;linarith [min_le_right a (min (b-a) (800-b)), min_le_right (b-a) (800-b)]
  let s := a-200*ε
  let t := b-a-B.δ*ε
  let u := 800-b-(600-B.δ)*ε
  have hs : 0 ≤ s := by unfold s;linarith
  have ht : 0 ≤ t := by unfold t;nlinarith [B.δ_small]
  have hu : 0 ≤ u := by unfold u;nlinarith [B.δ_pos]
  let f := fun x : ℝ => ε*x + s*smoothTransition (x/200) +
    t*smoothTransition ((x-200)/B.δ) + u*smoothTransition ((x-202)/198)
  have hd := B.δ_pos
  have hsmooth : ContDiff ℝ ∞ f := by
    have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    unfold f;fun_prop (disch := positivity)
  have hf : StrictMono f := by
    intro x y h
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left h he)
      (mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith : x/200 ≤ y/200)) hs))
      (mul_le_mul_of_nonneg_left (smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith : x-200 ≤ y-200) hd.le)) ht))
      (mul_le_mul_of_nonneg_left (smoothTransition.monotone
        (by linarith : (x-202)/198 ≤ (y-202)/198)) hu)
  have hfloor : f 0 = 0 := by
    simp only [f,smoothTransition.zero_of_nonpos (show (0-200)/B.δ ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hd.le),
      smoothTransition.zero_of_nonpos (show ((0:ℝ)-202)/198 ≤ 0 by norm_num)]
    norm_num
  have hi (x : ℝ) (hx : 400 ≤ x) : f x = 800-(800-x)*ε := by
    dsimp only [f]
    rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ x/200),
      smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith [B.δ_small] : B.δ ≤ x-200)),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ (x-202)/198)]
    unfold s t u;ring
  have htop : f 800 = 800 := by rw [hi _ (by norm_num)];ring
  have mid (x : ℝ) (hx : 200+B.δ ≤ x) (hj : x ≤ 202) :
      f x = b+(x-200-B.δ)*ε := by
    dsimp only [f]
    rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ x/200),
      smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith : B.δ ≤ x-200)),
      smoothTransition.zero_of_nonpos (by linarith : (x-202)/198 ≤ 0)]
    unfold s t;ring
  have hr : 4*(800-f 400) ≤ 3*(800-f (201+B.δ)) := by
    rw [hi _ le_rfl,mid _ (by linarith) (by linarith [B.δ_small])]
    linarith
  refine ⟨⟨f,hsmooth,hf,hfloor,htop,hr⟩,?_,?_⟩
  · change f 200 = a
    dsimp only [f]
    rw [smoothTransition.zero_of_nonpos (by norm_num : ((200:ℝ)-202)/198 ≤ 0)]
    norm_num [s];ring
  change f (200+B.δ) = b
  rw [mid _ le_rfl (by linarith [B.δ_small])]
  ring

end Board

namespace Grade
variable {B : Board} (G : Grade B)

theorem admissible {f : Plane → ℝ} (hf : Admissible f) : Admissible (G.φ ∘ f) := by
  refine ⟨G.smooth.comp hf.smooth,fun p hp hi => (congrArg G.φ (hf.rim p hp hi)).trans G.floor,
    fun p hp => G.floor.symm.trans_lt (G.inc (hf.pos p hp)),
    (congrArg G.φ hf.left).trans G.summit,(congrArg G.φ hf.right).trans G.summit,?_⟩
  intro p hp
  rw [← hf.maxima p hp]
  change (∀ᶠ q in 𝓝[frame] p, G.φ (f q) ≤ G.φ (f p)) ↔ (∀ᶠ q in 𝓝[frame] p, f q ≤ f p)
  simp only [G.inc.le_iff_le]

def floorLine (k : Bool) := G.φ (200+B.liftBy k)
def mountain (k : Bool) := G.φ ∘ B.land k ∘ B.transform.map

theorem mountain_ok (k : Bool) : Admissible (G.mountain k) :=
  G.admissible (B.transform.admissible (B.land_ok k))

def plain (B : Board) : Grade B where
  φ := id
  smooth := contDiff_id
  inc := strictMono_id
  floor := rfl
  summit := rfl
  room := by dsimp;linarith [B.δ_small]

end Grade
end Water.Trade
