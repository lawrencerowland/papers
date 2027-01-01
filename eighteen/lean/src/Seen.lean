import Translate

/-! Probabilities for the output alone. Fix a full finite block,
then read a number of older output bits without reading the corresponding inputs. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory
open MeasurableSpace
variable {p : Mass} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}
variable {μ ν : Measure World} {E : Set World}
variable {out inp : Bool → ℝ} [IsProbabilityMeasure μ]

def shows (i : ℤ) (u : Word) (bs : List Bool) : Set World :=
  {x | x ∈ cyl i u ∧ (page x (i-u.length) bs.length).map Prod.fst = bs}

@[simp] theorem seen_nil (i : ℤ) (u : Word) : shows i u [] = cyl i u := by
  ext; simp [shows,page]

theorem seen_add (i : ℤ) (u : Word) (b : Bool) (bs : List Bool) :
    shows i u (b::bs) =
      shows i (u++[(b,false)]) bs ∪ shows i (u++[(b,true)]) bs := by
  ext x
  have e : i - ((u.length + 1 : ℕ) : ℤ) = i - ↑u.length - 1 := by omega
  simp only [shows,mem_setOf_eq,cell_old,mem_union,List.length_append,List.length_singleton,
    List.length_cons,page,List.map_cons,List.cons.injEq,e]
  rcases h : x (i-↑u.length) with ⟨a,z⟩
  cases z <;> simp [h,and_assoc,sub_add_eq_sub_sub]

theorem seen_apart (i : ℤ) (u : Word) (b : Bool) (bs : List Bool) :
    Disjoint (shows i (u++[(b,false)]) bs) (shows i (u++[(b,true)]) bs) := by
  rw [Set.disjoint_left]
  intro x h k
  have eq := (cell_old.mp h.1).2.symm.trans (cell_old.mp k.1).2
  simp at eq

theorem seen_meas (i : ℤ) (u : Word) (bs : List Bool) : MeasurableSet (shows i u bs) := by
  induction bs generalizing u with
  | nil => rw [seen_nil];exact past_le _ _ (in_past _ _)
  | cons b bs ih => rw [seen_add];exact (ih _).union (ih _)

theorem real_union {A B : Set World} (h : Disjoint A B) (b : MeasurableSet B) :
    (μ (A ∪ B)).toReal = (μ A).toReal + (μ B).toReal := by
  rw [measure_union h b, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem seen_prob (h : Rep μ p) (g : ∀ w, 0 ≤ p w) (i : ℤ) (u : Word) (bs : List Bool) :
    (μ (shows i u bs)).toReal = marginal bs (fun w => p (u++w)) := by
  induction bs generalizing u with
  | nil =>
    rw [seen_nil,h,ENNReal.toReal_ofReal (g _),marginal,List.append_nil]
  | cons b bs ih =>
    rw [seen_add,real_union (seen_apart ..) (seen_meas ..),ih,ih,← marginal.add,marginal]
    simp only [List.append_assoc,List.singleton_append]

theorem all_outputs (h : Rep μ p) (g : ∀ w, 0 ≤ p w) (i : ℤ) (bs : List Bool) :
    (μ {x | (page x i bs.length).map Prod.fst = bs}).toReal = marginal bs p := by
  have e := seen_prob h g i [] bs
  simpa only [shows,nil_cell,mem_univ,true_and,List.length_nil,Nat.cast_zero,
    sub_zero,List.nil_append] using e

theorem erase_oldest (h : Rep μ p) (g : ∀ w, 0 ≤ p w) (w : Word) :
    p (w ++ [(false,false)]) + p (w ++ [(false,true)]) +
    (p (w ++ [(true,false)]) + p (w ++ [(true,true)])) = p w := by
  have u : cyl 0 w = shows 0 w [false] ∪ shows 0 w [true] := by
    ext x; simp [shows,page]
    cases (x (-↑w.length)).1 <;> simp
  have d : Disjoint (shows 0 w [false]) (shows 0 w [true]) := by
    rw [Set.disjoint_left]
    intro x a b
    have := a.2.symm.trans b.2
    simp at this
  have k := congrArg (fun A => (μ A).toReal) u
  dsimp only at k
  rw [h, ENNReal.toReal_ofReal (g _), real_union d (seen_meas ..),
    seen_prob h g,seen_prob h g] at k
  exact k.symm

end Line
end
end Eighteen
