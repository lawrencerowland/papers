import FixedStart
/-! One fixed test of a colour. The even digits carry a complete analytic test and the odd ones allow continuous injections. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {j : P → Baire} {D : Set P}
variable {z w : Hue} {v : Baire} {a : Word} {m n : ℕ}

def evenInput (a : Word) : Word := fun n => a (2*n)

def pairedInput (a : Word) (v : Baire) : Word :=
  fun n => if n%2=0 then a (n/2) else
    decide (v (n/2).unpair.1 = (n/2).unpair.2)

def masterQuestion : Shade := paintWord '' (evenInput ⁻¹' DC)

theorem master_analytic : AnalyticSet masterQuestion :=
  (upper.preimage (show Continuous evenInput from
    continuous_pi fun _ => continuous_apply _)).image_of_continuous paint_cont

theorem paired_even (a : Word) (v : Baire) : evenInput (pairedInput a v) = a := by
  funext n
  rw [evenInput,pairedInput,if_pos (by omega),show 2*n/2=n by omega]

theorem paired_odd (a : Word) (v : Baire) (i k : ℕ) :
    pairedInput a v (2 * Nat.pair i k + 1) = true ↔ v i = k := by
  rw [pairedInput,if_neg (by omega),show (2*Nat.pair i k+1)/2=Nat.pair i k by omega,Nat.unpair_pair]
  exact decide_eq_true_iff _

theorem pair_reader {f : P → Word} (h : Continuous f) (v : Continuous j) (s : Injective j) :
    Continuous (fun x => pairedInput (f x) (j x)) ∧
    Injective (fun x => pairedInput (f x) (j x)) := by
  constructor
  · apply continuous_pi
    intro n
    by_cases e : n%2=0
    · simp only [pairedInput,if_pos e]
      exact (continuous_apply _).comp h
    simp only [pairedInput,if_neg e]
    exact (show Continuous (fun i : ℕ => decide (i = (n/2).unpair.2)) from
      continuous_of_discreteTopology).comp ((continuous_apply _).comp v)
  intro x y e
  apply s
  funext i
  have a := congrFun e (2 * Nat.pair i (j y i) + 1)
  exact (paired_odd _ _ _ _).mp (a.trans ((paired_odd _ _ _ _).mpr rfl))

theorem master_dial (v : Continuous j) (s : Injective j) (h : AnalyticSet D) :
    ∃ f : P → Hue, Continuous f ∧ Injective f ∧ ∀ x, f x ∈ masterQuestion ↔ x ∈ D := by
  obtain ⟨g,c,w⟩ := central_complete.2 _ (h.image_of_continuous v)
  obtain ⟨a,b⟩ := pair_reader (c.comp v) v s
  refine ⟨_,paint_cont.comp a,paint_inj.comp b,fun x => ?_⟩
  have k : pairedInput (g (j x)) (j x) ∈ evenInput ⁻¹' DC ↔ x ∈ D := by
    rw [mem_preimage,paired_even,w]
    exact s.mem_set_image
  exact ⟨fun ⟨y,p,e⟩ => k.mp (by have a := paint_inj e;rw [a] at p;exact p),fun p => mem_image_of_mem _ (k.mpr p)⟩
end
end Lens

#print axioms Lens.master_analytic
#print axioms Lens.paired_even
#print axioms Lens.paired_odd
#print axioms Lens.pair_reader
#print axioms Lens.master_dial
