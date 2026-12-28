import Grooves.Answers
import Grooves.Windows
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route Budgets

def budgetRegion (N : Ruler) (f : Plane → ℝ) : Set (ℝ × ℝ) :=
  {p | fitsR N f p.1 p.2}

variable {f g h : Plane → ℝ} {N : Ruler} {r : ℝ}

/-- Horizontal inclusion controls the whole budget set and each individual minimum. -/
theorem record_bounds (hm : Matched f g) (hr : 0 ≤ r)
    (hs : fitsR N f (N.step P Q+r) 400)
    (hh : ∀ d b, fitsR N h d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) :
    budgetRegion N f = budgetRegion N g ∧ budgetRegion N f ⊆ budgetRegion N h ∧
    (∀ d b, fitsR N h d b → fitsR N f (d+r) b) ∧
    EMetric.hausdorffEdist (budgetRegion N f) (budgetRegion N h) ≤ ENNReal.ofReal r ∧
    (∀ b : ℝ, 400 ≤ b → leastDistance (budgetRegion N f) b ∈ Icc (N.step P Q) (N.step P Q+r)) ∧
    ∀ F : ℝ × ℝ → ℝ, Monotone F →
      value (budgetRegion N h) F = F (N.step P Q,400) ∧
      value (budgetRegion N f) F ∈ Icc (F (N.step P Q,400)) (F (N.step P Q+r,400)) ∧
      (horizontalGrowth F → value (budgetRegion N f) F ≤ value (budgetRegion N h) F + r) := by
  have hfg : budgetRegion N f = budgetRegion N g :=
    Set.ext (fun p => hm.2.2.2.2.2.2.2.2.2.1 N p.1 p.2)
  have hlow : ∀ p ∈ budgetRegion N f, (N.step P Q,(400:ℝ)) ≤ p :=
    fun p hp => ⟨fits_distance hp,(hm.2.2.2.2.2.2.2.2.2.2.1 N p.2).mp ⟨p.1,hp⟩⟩
  have hsub : budgetRegion N f ⊆ budgetRegion N h :=
    fun p hp => (hh p.1 p.2).mpr (hlow p hp)
  have shift : ∀ d b, fitsR N h d b → fitsR N f (d+r) b := by
    intro d b ha
    obtain ⟨hd,hb⟩ := (hh d b).mp ha
    exact wait_until hs (by linarith) hb
  refine ⟨hfg,hsub,shift,edist_bound hr hsub shift,?_,?_⟩
  · intro b hb
    exact distance_bounds hlow (wait_until hs le_rfl hb)
  intro F hF
  have hv : value (budgetRegion N h) F = F (N.step P Q,400) :=
    exact_corner (fun p hp => (hh p.1 p.2).mp hp)
      ((hh _ _).mpr ⟨le_rfl,le_rfl⟩) hF
  have hb := corner_bounds (r := r) hlow hs hF
  refine ⟨hv,hb,fun hc => ?_⟩
  rw [hv]
  exact hb.2.trans (hc _ _ _ hr)

/-- A single sequence, simultaneous in ground norm, budget, and objective. -/
theorem robust_instability :
    ∃ (h : Plane → ℝ) (f g : ℕ → Plane → ℝ),
      Admissible h ∧ bestPass h = 400 ∧ (∀ R, price R h h = 400) ∧
      (∀ N d b, fitsR N h d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) ∧
      ∀ n, Matched (f n) (g n) ∧
        (∀ p, h p-f n p ∈ Icc 0 (gap n) ∧ h p-g n p ∈ Icc 0 (gap n)) ∧
        ∀ N : Ruler, 400+(n:ℝ) < price N (f n) (g n) ∧
          budgetRegion N (f n) = budgetRegion N (g n) ∧ budgetRegion N (f n) ⊆ budgetRegion N h ∧
          (∀ d b, fitsR N h d b → fitsR N (f n) (d+gap n) b) ∧
          EMetric.hausdorffEdist (budgetRegion N (f n)) (budgetRegion N h) ≤ ENNReal.ofReal (gap n) ∧
          (∀ b : ℝ, 400 ≤ b →
            leastDistance (budgetRegion N (f n)) b ∈ Icc (N.step P Q) (N.step P Q+gap n)) ∧
          ∀ F : ℝ × ℝ → ℝ, Monotone F →
            value (budgetRegion N h) F = F (N.step P Q,400) ∧
            value (budgetRegion N (f n)) F ∈ Icc (F (N.step P Q,400)) (F (N.step P Q+gap n,400)) ∧
            (horizontalGrowth F → value (budgetRegion N (f n)) F ≤ value (budgetRegion N h) F + gap n) := by
  obtain ⟨h,f,g,ha,hp,hc,hh,hs,_⟩ := sequence_example
  refine ⟨h,f,g,ha,hp,hc,hh,?_⟩
  intro n
  obtain ⟨hm,ht,hN,_⟩ := hs n
  exact ⟨hm,ht,fun N => ⟨(hN N).1,record_bounds hm (gap_pos n).le (hN N).2 (hh N)⟩⟩

/-- A small relative Lipschitz constant controls the cost on one short individual route. -/
theorem difference_bound (N R : Ruler) (f g : Plane → ℝ) (d b s : ℝ)
    (hm : Matched f g) (hf : fitsR N f d b) (hs : 0 ≤ s)
    (he : ∀ x ∈ frame, ∀ y ∈ frame, |(g x-f x)-(g y-f y)| ≤ s*N.step x y) :
    400 ≤ price R f g ∧ price R f g ≤ b+s*d/2 := by
  rw [ruler_independent R N]
  refine ⟨cost_at_least hm ?_,?_⟩
  · intro B D hw
    obtain ⟨T,hT⟩ := (shared_iff (pair_ok hm)).mpr hw
    exact (hm.2.2.2.2.2.2.2.2.2.2.1 N B).mp ⟨D,T,hT _ (Or.inl rfl)⟩
  have hc : Calibrated N f g s := by
    refine ⟨⟨hs,he⟩,?_⟩
    change g (-1,-1)-f (-1,-1) = g (1,1)-f (1,1)
    rw [hm.2.1.left,hm.2.2.1.left,hm.2.1.right,hm.2.2.1.right]
  obtain ⟨T,hT⟩ := hf
  apply csInf_le (bounded_below _ _ _)
  refine ⟨d,(shared_iff (pair_ok hm)).mp ⟨T,?_⟩⟩
  rintro u (rfl|hu)
  · exact hT.bigger
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hs T.nonneg) (by norm_num)))
  rw [mem_singleton_iff.mp hu]
  exact T.bill.mp (charge_error hc (T.bill.mpr hT))

end Sharp
end Grooves
