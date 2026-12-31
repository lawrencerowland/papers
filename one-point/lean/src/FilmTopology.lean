import LensRepeats
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.Pi
/-! Finite observations control the product topology. The minimality proof uses this at each fixed precision. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

def advance (x : Reel) : Reel := fun i => x (i+1)
theorem advance_cont : Continuous advance :=
  continuous_pi fun i => continuous_apply (i+1)
theorem shift (x : Reel) (t i : ℕ) : advance^[t] x i = x (t+i) := by
  induction t generalizing i with
  | zero => simp
  | succ t h =>
    rw [iterate_succ_apply']
    exact (h (i+1)).trans (by rw [show t+(i+1)=t+1+i by omega])

def fit (n : ℕ) (a b : Reel) := ∀ i < n, readAt n (a i) = readAt n (b i)
def patch (n : ℕ) (b : Reel) := {a | fit n a b}

theorem finite_view (n : ℕ) (b : Reel) : IsClopen (patch n b) := by
  let D := fun v : Reel => fun i : Fin n => readAt n (v i)
  have c : Continuous D := continuous_pi fun i => (read_cont n).comp (continuous_apply _)
  have e : patch n b = D ⁻¹' {D b} := by
    ext x
    exact ⟨fun y => funext fun i => y i i.isLt,fun y i v =>
      congrFun (show D x = D b from y) ⟨i,v⟩⟩
  rw [e]
  exact ⟨isClosed_singleton.preimage c,(isOpen_discrete _).preimage c⟩

theorem approach {x : Reel} {f : ℕ → Reel} (l : ∀ n, fit n (f n) x) :
    Tendsto f atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have b (k : ℕ) : ∀ᶠ n in atTop, readAt k (x i) = readAt k (f n i) :=
    (eventually_ge_atTop (i+k+1)).mono fun n a =>
      low_view ((l n i (by omega)).symm) (by omega)
  have w : Tendsto (fun n => readAt 1 (f n i)) atTop (𝓝 (readAt 1 (x i))) :=
    tendsto_const_nhds.congr' (b 1)
  have u : Tendsto (fun n => (f n i).1) atTop (𝓝 (x i).1) :=
    (continuous_fst.tendsto (readAt 1 (x i))).comp w
  have v : Tendsto (fun n => (f n i).2.1) atTop (𝓝 (x i).2.1) :=
    (continuous_snd.fst.tendsto (readAt 1 (x i))).comp w
  have d : Tendsto (fun n => (f n i).2.2) atTop (𝓝 (x i).2.2) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    apply (b (j+1)).mono
    intro n e
    exact congrArg (fun z : Bool × Digit × Chips (j+1) => z.2.2 ⟨j,Nat.lt_succ_self j⟩) e
  exact u.prod_mk_nhds (v.prod_mk_nhds d)

theorem precision {V : Set Reel} {x : Reel} (o : IsOpen V) (e : x ∈ V) :
    ∃ n, patch n x ⊆ V := by
  by_contra b
  have d (n : ℕ) : ∃ a ∈ patch n x, a ∉ V := not_subset.mp (fun h => b ⟨n,h⟩)
  choose f l h using d
  exact o.isClosed_compl.mem_of_tendsto (approach (f:=f) l) (eventually_of_forall h) e

theorem occurs (u v : Tag) (n : ℕ) : Often (fun t => 0 < t ∧ advance^[t] (reel u) ∈ patch n (reel v)) :=
  (repeats u v n).weaken fun t e => ⟨e.1,fun i q =>
    by rw [shift];exact e.2.2 _ (q.trans (grows n))⟩

end
end Lens

#print axioms Lens.advance_cont
#print axioms Lens.shift
#print axioms Lens.finite_view
#print axioms Lens.approach
#print axioms Lens.precision
#print axioms Lens.occurs
