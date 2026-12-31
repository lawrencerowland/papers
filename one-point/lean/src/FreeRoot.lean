import DifferentStarts
/-! The root row is an independent coordinate. A whole copy of Cantor space can be pinned down, with its root value chosen after the Borel rule. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {x : Script} {z : Hue} {h : Script → Word}
variable [Layout] {f : Script → Tape} {M : Reports}

def splice (c : ℕ → Script) (u : Word) : Script
  | [] => u
  | i::p => c i p

theorem splice_cont (c : ℕ → Script) : Continuous (splice c) := by
  refine continuous_pi ?_
  rintro (_|⟨i,p⟩)
  · exact continuous_id
  · exact continuous_const

theorem splice_inj (c : ℕ → Script) : Injective (splice c) :=
  fun _ _ h => congrFun h []

theorem force_copy (w : fixedFamily f) (v : byBits h) :
    ∃ r : Word → Script, Continuous r ∧ Injective r ∧ ∀ t, r t [] = t ∧
      compulsory (f (r t)) (paintWord (h (r t))) := by
  choose c b using fun n => all_scripts (v n)
  refine ⟨splice c,splice_cont c,splice_inj c,fun t => ⟨rfl,?_⟩⟩
  let x := splice c t
  have p (z : Hue) (e : (x,z) ∈ forest) : z = paintWord (h x) := by
    obtain ⟨r,s,d,y⟩ := e
    change z = reading r at y
    rw [y]
    funext n
    have a : r n [] = h x n := Bool.eq_iff_iff.mpr (b n x (r n) (s n) (d n))
    exact congrArg printBit a
  obtain ⟨y,e⟩ := forest_total x
  refine ⟨(w.2.2.2 x _).mpr (p y e ▸ e),fun K a g => ?_⟩
  obtain ⟨z,u,l⟩ := (w.2.2.1 x _).mp ⟨K,a,g,Subset.rfl⟩
  exact (p z l) ▸ u

theorem report_copy (w : fixedFamily f) (v : transparentReports M)
    (a : ∀ i x, IsClosed (M i x) ∧ available nextBit torch screen (f x) (M i x))
    (b : byBits h) :
    ∃ r : Word → Script, Continuous r ∧ Injective r ∧ ∀ t, r t [] = t ∧
      compulsory (f (r t)) (paintWord (h (r t))) ∧ ∀ i, M i (r t) = univ := by
  obtain ⟨r,u,i,e⟩ := force_copy w (missing_choice v b)
  refine ⟨r,u,i,fun t => ?_⟩
  obtain ⟨l,d⟩ := e t
  have g (j) : paintWord (chooseDigit M h (r t)) ∈ M j (r t) := by
    obtain ⟨K,p,q,m⟩ := (a j _).2
    exact m (d.2 K p q)
  obtain ⟨y,q⟩ := no_missing h g
  rw [q] at d
  exact ⟨l,d,fun j => entire_report (a j _).1 (y j)⟩
end
end Lens

#print axioms Lens.splice_cont
#print axioms Lens.splice_inj
#print axioms Lens.force_copy
#print axioms Lens.report_copy
