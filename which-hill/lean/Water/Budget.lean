import Water.Principle
import TwoSummits

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

open TwoSummits
open scoped NNReal

/-! Use exactly the published clock and the published total-descent
predicate. This includes every finite sample of every continuous walk. -/

def clock (t : ℝ) := (t+1)/2

theorem clock_in : MapsTo clock times unit := by
  intro x hx
  unfold clock
  constructor <;> linarith [hx.1,hx.2]

theorem clock_mono : Monotone clock := by
  intro s t h
  unfold clock
  linarith

@[simp] theorem clock_start : clock (-1) = 0 := by norm_num [clock]
@[simp] theorem clock_end : clock 1 = 1 := by norm_num [clock]

theorem clock_pace : LipschitzOnWith 1 clock times := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s _ t _
  simp only [clock,Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,add_sub_add_right_eq_sub]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg (s-t)]

variable {Ω D : Set ℂ} {f : ℂ → ℝ} {P Q : ℂ} {d b : ℝ}

namespace Trail

variable (T : Trail Ω f P Q d)

def itinerary (t : ℝ) : ℂ := T.route (clock t)
@[simp] theorem depart : T.itinerary (-1) = P := by simp [itinerary,T.start]
@[simp] theorem arrive : T.itinerary 1 = Q := by simp [itinerary,T.finish]

theorem travel : MapsTo T.itinerary times Ω := fun _ h => T.stays _ (clock_in h)

theorem finite_speed : ∃ K : ℝ≥0, LipschitzOnWith K T.itinerary times :=
  ⟨_,T.pace.comp clock_pace clock_in⟩

theorem within : Within (f ∘ T.itinerary) d := by
  intro n τ hm ha hb
  let v := fun i => T.w (clock (τ i))
  have hr (i : ℕ) (hi : i ≤ n) : clock (τ i) ∈ unit :=
    clock_in ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (v (i+1)-v i)) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have ht := Finset.mem_range.mp hi
    obtain ⟨_,hw,hf⟩ := T.control _ (hr i ht.le) _ (hr _ ht) (clock_mono (hm (Nat.le_succ i)))
    exact max_le hf (sub_nonneg.mpr hw)
  rw [Finset.sum_range_sub]
  simp [v,ha,hb,T.first,T.last]

end Trail

def bills (D : Set ℂ) (f : ℂ → ℝ) (P Q : ℂ) :=
  {d | ∃ γ : ℝ → ℂ, ContinuousOn γ times ∧ MapsTo γ times D ∧ γ (-1) = P ∧
    γ 1 = Q ∧ Within (f ∘ γ) d}

theorem Trail.bill (T : Trail Ω f P Q d) (hi : Ω ⊆ D) : d ∈ bills D f P Q :=
  ⟨T.itinerary,T.finite_speed.choose_spec.continuousOn,T.travel.mono_right hi,
    T.depart,T.arrive,T.within⟩

theorem cut {S : Set ℝ} (hl : ∀ d ∈ S, b ≤ d) (hu : ∀ L > b, ∃ d < L, d ∈ S) :
    sInf S = b := by
  obtain ⟨d,_,hd⟩ := hu (b+1) (by linarith)
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨d,hd⟩ hl ?_
  exact fun L hL => (hu L hL).imp fun _ h => h.symm


theorem core_compact (hk : IsCompact D) (hi : Ω ⊆ D) (hc : ContinuousOn f D)
    (hr : ∀ z ∈ D, z ∉ Ω → f z ≤ 0) {a : ℝ} (ha : 0 < a) :
    IsCompact (core Ω f a) := by
  have he : core Ω f a = {x ∈ D | a ≤ f x} := by
    ext x
    exact ⟨fun h => ⟨hi h.1,h.2⟩,fun h => ⟨by
      by_contra hn
      exact (ha.trans_le (h.2.trans (hr x h.1 hn))).false,h.2⟩⟩
  rw [he]
  exact hk.of_isClosed_subset (hk.isClosed.isClosed_le continuousOn_const hc) (fun _ h => h.1)

end Water.Down
