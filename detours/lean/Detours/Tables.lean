import Detours.Pairs

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f : Plane → ℝ} {c : ℝ}

/-- The template needs only unbounded costs near 400. -/
theorem old_pairs (hf : Admissible f) (hc : c < 400) (hs : bestPass f = 400)
    (hx : ∀ d, ¬ crosses f 400 d) :
    ∃ x, x 0 = c ∧ Levels x ∧
      ∀ n : ℕ, ∃ d, crosses f (x (2*n+1)) d ∧ ¬ crosses f (x (2*n+2)) ((n+1:ℝ)*d) := by
  apply forms c hc (fun n a b => ∃ d, crosses f a d ∧ ¬ crosses f b ((n+1:ℝ)*d))
  intro n z hz
  obtain ⟨a,h₁,h₂⟩ := exists_between hz
  obtain ⟨d,hd⟩ := known hf (h₂.trans_eq hs.symm)
  by_contra! hn
  apply hx ((n+1:ℝ)*d)
  apply close_floor hf.smooth.continuous
  intro δ hδ
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt h₂ (sub_lt_self 400 hδ))
  exact Water.Detour.lower (hn a b h₁ (max_lt_iff.mp hb).1 hb' d hd) (max_lt_iff.mp hb).2.le

def matchRise (μ : Measure ℝ) (K s t : ℝ) :=
  ∀ f, Control f K → law f = μ → ∀ d, crosses f s d → crosses f t (2*d)

end Jump
end Detours
