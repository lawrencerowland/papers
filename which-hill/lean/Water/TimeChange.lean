import Water.Patterns

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.FixedFloor
open Paired Paired.Sard

open Last
open Down

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Change the clock on a rectifiable walk without changing the floor
or increasing any descent budget. A monotone distance account can pause.
We use the common boundary of two time intervals, so do not need to
assume that the account is continuous. -/

theorem first_time : (-1 : ℝ) ∈ times := by norm_num [times]
theorem last_time : (1 : ℝ) ∈ times := by norm_num [times]

def before (v : ℝ → ℝ) (c : ℝ) := {r ∈ times | v r ≤ c}
def after (v : ℝ → ℝ) (c : ℝ) := {r ∈ times | c ≤ v r}
def cutAt (v : ℝ → ℝ) (c r : ℝ) :=
  r ∈ times ∧ r ∈ closure (before v c) ∧ r ∈ closure (after v c)

variable {v : ℝ → ℝ} {p : ℝ → Plane}

theorem cuts (h : a ∈ Icc (v (-1)) (v 1)) : ∃ x, cutAt v a x := by
  apply isPreconnected_closed_iff.mp (show IsPreconnected times from isPreconnected_Icc)
    _ _ isClosed_closure isClosed_closure
  · intro u hu
    exact (le_total (v u) a).imp (fun h => subset_closure ⟨hu,h⟩)
      (fun h => subset_closure ⟨hu,h⟩)
  · exact ⟨_,first_time,subset_closure ⟨first_time,h.1⟩⟩
  exact ⟨_,last_time,subset_closure ⟨last_time,h.2⟩⟩

theorem ordered (hm : MonotoneOn v times) (h : a < b) (hx : cutAt v a x)
    (hy : cutAt v b y) : x ≤ y := by
  have hi : before v a ×ˢ after v b ⊆ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    rintro ⟨s,t⟩ ⟨⟨hs,hs'⟩,ht,ht'⟩
    exact le_of_not_gt fun he => (not_lt_of_ge (hm ht hs he.le)) (hs'.trans_lt (h.trans_le ht'))
  have hi' := closure_minimal hi isClosed_le_prod
  rw [closure_prod_eq] at hi'
  exact hi' (a := (x,y)) ⟨hx.2.1,hy.2.2⟩

theorem paced (hp : ContinuousOn p times)
    (hd : ∀ x ∈ times, ∀ y ∈ times, x ≤ y → dist (p x) (p y) ≤ v y-v x)
    (h : a < b) (hx : cutAt v a x) (hy : cutAt v b y) :
    dist (p x) (p y) ≤ b-a := by
  have hm : MonotoneOn v times := fun s hs t ht hst =>
    sub_nonneg.mp (dist_nonneg.trans (hd s hs t ht hst))
  rcases (ordered hm h hx hy).eq_or_lt with rfl|hlt
  · rw [dist_self];exact sub_nonneg.mpr h.le
  have hs : IsClosed (times ×ˢ times) := isClosed_Icc.prod isClosed_Icc
  have hlu : ContinuousOn (p ∘ Prod.fst) (times ×ˢ times) :=
    hp.comp continuousOn_fst (fun _ he => he.1)
  have hru : ContinuousOn (p ∘ Prod.snd) (times ×ˢ times) :=
    hp.comp continuousOn_snd (fun _ he => he.2)
  have H := (isClosed_le (continuous_snd (X := ℝ) (Y := ℝ)) continuous_fst).union
    (hs.isClosed_le (continuous_dist.comp_continuousOn (hlu.prodMk hru))
      (continuousOn_const (c := b-a)))
  have hi : after v a ×ˢ before v b ⊆
      {z : ℝ × ℝ | z.2 ≤ z.1} ∪
      {z ∈ times ×ˢ times | dist (p z.1) (p z.2) ≤ b-a} := by
    rintro ⟨s,t⟩ ⟨⟨hs,hs'⟩,ht,ht'⟩
    rcases le_total t s with he|he
    · exact Or.inl he
    exact Or.inr ⟨⟨hs,ht⟩,(hd _ hs _ ht he).trans (sub_le_sub ht' hs')⟩
  have hi' := closure_minimal hi H
  rw [closure_prod_eq] at hi'
  exact ((hi' (a := (x,y)) ⟨hx.2.2,hy.2.1⟩).resolve_left hlt.not_ge).2

end Water.FixedFloor
