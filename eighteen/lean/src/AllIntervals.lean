import Fresh

/-! All windows on one event of probability one. The fresh-input
condition also implies the full iid marginal on that side. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory
open MeasurableSpace
variable {p : Mass} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}
variable {μ ν : Measure World} {E : Set World}
variable {out inp : Bool → ℝ} [IsProbabilityMeasure μ]

def inputEvent (i : ℤ) (bs : List Bool) : Set World :=
  {x | (page x i bs.length).map Prod.snd = bs}

theorem split_event (i : ℤ) (b : Bool) (bs : List Bool) :
    inputEvent i (b::bs) = inputEvent (i-1) bs ∩ {x | (x i).2 = b} := by
  ext; simp [inputEvent,page,and_comm]

theorem measurable_input (i : ℤ) (bs : List Bool) : MeasurableSet[past i] (inputEvent i bs) := by
  induction bs generalizing i with
  | nil => simp [inputEvent,page]
  | cons b bs ih =>
    rw [split_event]
    apply MeasurableSet.inter (past_increases (show i-1 ≤ i by omega) _ (ih _))
    have e : {x : World | (x i).2 = b} = cyl i [(false,b)] ∪ cyl i [(true,b)] := by
      ext x
      simp only [mem_setOf_eq,mem_union,cell_new,nil_cell,mem_univ,and_true]
      rcases h : x i with ⟨a,z⟩
      cases a <;> simp [h]
    rw [e]
    exact (in_past ..).union (in_past ..)

theorem fresh_iid (k : Fresh μ inp) (b : ∀ z, 0 ≤ inp z) (i : ℤ) (bs : List Bool) :
    μ (inputEvent i bs) = ENNReal.ofReal (product inp bs) := by
  induction bs generalizing i with
  | nil => simp [inputEvent,page,product]
  | cons z bs ih =>
    rw [split_event,k _ _ (measurable_input ..),ih,product,ENNReal.ofReal_mul (b _)]

theorem bounded_iff (h : Rep μ p) (n : ℕ) :
    Bound p agree n ↔ ∀ᵐ x ∂μ, ∀ i : ℤ, Three agree (page x i n) := by
  rw [ae_all_iff]
  constructor
  · intro b i
    have pos : ∀ᵐ x ∂μ, ∀ w : Word, x ∈ cyl i w → 0 < p w := by
      rw [ae_all_iff]
      intro w
      by_cases z : 0 < p w
      · exact eventually_of_forall (fun _ _ => z)
      rw [ae_iff]
      apply measure_mono_null _ (show μ (cyl i w) = 0 by
        rw [h, ENNReal.ofReal_of_nonpos (le_of_not_gt z)])
      intro x e
      exact of_not_not (fun v => e (fun a => False.elim (v a)))
    filter_upwards [pos] with x q
    exact b _ (page_len ..) (q _ (by simp [cyl]))
  · intro ae w e t
    by_contra v
    have l : μ (cyl 0 w) = 0 := by
      apply measure_mono_null _ (ae_iff.mp (ae 0))
      intro x g
      rw [cyl,mem_setOf_eq,e] at g
      show ¬ Three agree (page x 0 n)
      rwa [g]
    rw [h] at l
    exact (ENNReal.ofReal_pos.mpr t).ne' l

end Line
end
end Eighteen
