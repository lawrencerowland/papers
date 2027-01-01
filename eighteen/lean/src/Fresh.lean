import Seen

/-! Freshness against every event in the strict joint past. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory
open MeasurableSpace
variable {p : Mass} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}
variable {μ ν : Measure World} {E : Set World}
variable {out inp : Bool → ℝ} [IsProbabilityMeasure μ]

def Fresh (μ : Measure World) (inp : Bool → ℝ) :=
  ∀ (i : ℤ) (E : Set World), MeasurableSet[past (i-1)] E →
    ∀ z : Bool, μ (E ∩ {x | (x i).2 = z}) = ENNReal.ofReal (inp z) * μ E

theorem split_input (i : ℤ) (w : Word) (z : Bool) :
    μ (cyl (i-1) w ∩ {x | (x i).2 = z}) =
    μ (cyl i ((false,z)::w)) + μ (cyl i ((true,z)::w)) := by
  have u : cyl (i-1) w ∩ {x | (x i).2 = z} =
      cyl i ((false,z)::w) ∪ cyl i ((true,z)::w) := by
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,mem_union,cell_new]
    rcases h : x i with ⟨a,b⟩
    cases a <;> simp [h,and_comm]
  rw [u, measure_union _ (past_le i _ (in_past ..))]
  rw [Set.disjoint_left]
  intro x a b
  have e := (cell_new.mp a).1.symm.trans (cell_new.mp b).1
  simp at e

theorem past_fresh (h : Rep μ p) (g : Law out inp p) (b : ∀ z, 0 ≤ inp z) :
    Fresh μ inp := by
  intro i E k z
  have aux (w : Word) :
      (μ.restrict {x | (x i).2 = z}) (cyl (i-1) w) =
      (ENNReal.ofReal (inp z) • μ) (cyl (i-1) w) := by
    rw [Measure.restrict_apply (past_le _ _ (in_past _ _)),split_input,
      Measure.smul_apply,smul_eq_mul,h,h,h,← ENNReal.ofReal_add (g.nonneg _) (g.nonneg _),
      g.fresh, ENNReal.ofReal_mul (b _)]
  have r := on_past _ _ aux k
  rwa [Measure.restrict_apply (past_le _ _ k), Measure.smul_apply,smul_eq_mul] at r

theorem finite_fresh (h : Rep μ p) (g : ∀ w, 0 ≤ p w) (b : ∀ z, 0 ≤ inp z)
    (k : Fresh μ inp) (w : Word) (z : Bool) :
    p ((false,z)::w) + p ((true,z)::w) = inp z * p w := by
  have f := k 0 _ (in_past _ w) z
  rw [split_input] at f
  have u := congrArg ENNReal.toReal f
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_mul,
    h,h,h,ENNReal.toReal_ofReal (g _),ENNReal.toReal_ofReal (g _),ENNReal.toReal_ofReal (g _),
    ENNReal.toReal_ofReal (b _)] at u

def Output (μ : Measure World) (out : Bool → ℝ) :=
  ∀ (i : ℤ) (bs : List Bool), μ {x | (page x i bs.length).map Prod.fst = bs} =
    ENNReal.ofReal (product out bs)

theorem given_output (h : Rep μ p) (g : Law out inp p) : Output μ out := by
  intro i bs
  rw [← g.iid,← all_outputs h g.nonneg i,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem given_law (h : Stationary μ) (a : ∀ z, 0 ≤ out z) (b : ∀ z, 0 ≤ inp z)
    (k : Fresh μ inp) (l : Output μ out) : Law out inp (masses μ) := by
  have g (w) : 0 ≤ masses μ w := ENNReal.toReal_nonneg
  have rep := represents h
  refine ⟨by simp [masses,nil_cell],g,erase_oldest rep g,finite_fresh rep g b k,?_⟩
  intro bs
  rw [← all_outputs rep g 0,l,ENNReal.toReal_ofReal]
  induction bs with
  | nil => simp [product]
  | cons x xs ih => exact mul_nonneg (a _) ih

end Line
end
end Eighteen
