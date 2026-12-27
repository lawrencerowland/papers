import Climb.Comparison
import Climb.Whole
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

theorem ascent (hf : Admissible f) (T : Journey N P Q d) :
    billedR f T b ↔ ∀ (n : ℕ) (τ : ℕ → ℝ), Monotone τ → τ 0 = -1 → τ n = 1 →
    ∑ i ∈ Finset.range n, max (f (T.go (d*((τ (i+1)+1)/2))) -
      f (T.go (d*((τ i+1)/2)))) 0 ≤ b := by
  rw [T.equiv,same_bill T.slow hf]
  simp only [climbs,Journey.slow,Down.clock,show ∀ t : ℝ, 2*d*t/2 = d*t from fun _ => by ring]

theorem flexible {E : ℝ} (hg : Admissible g) (hp : bestPass g = 400)
    (hs : shareR N f g) (hf : fitsR N f d 412) (hd : d ≤ 8.2) (he : 0 < E) :
    ∃ e, shortestR N g (412+E) e ∧ e ≤ 8.2+(8.2-2*N.diag)*12/E := by
  have hh : ∀ l : ℝ, 0 < l → ∀ e c, bestR N g l e c →
      ∀ v w, fitsR N f v w → e+l*c ≤ v+l*w := by
    intro l hl e c h
    obtain ⟨T,ht⟩ := h.1
    exact ((hs l hl e T c).1.mpr ⟨T.bill.mpr ht,h⟩).2.2
  obtain ⟨e,he',hu⟩ := extraR hg hp hh hf he
  exact ⟨e,he',hu.trans (add_le_add hd (div_le_div_of_nonneg_right (by linarith) he.le))⟩

theorem plain {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ f g, Ring.paired f g ∧ shareR euclidean f g ∧ (∀ p, |f p-g p| < δ) ∧
      ∃ d e, shortestR euclidean f 412 d ∧ shortestR euclidean g 412 e ∧ d ≤ 8.2 ∧ K*d < e := by
  obtain ⟨f,g,hp,hq,hu⟩ := unbounded hK hδ
  exact ⟨f,g,hp.1,hp.2 euclidean,hq,hu euclidean⟩

end Climb.Map
