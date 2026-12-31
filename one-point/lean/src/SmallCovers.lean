import OneReader
/-! A compact metric space has finite lists of small closed balls. Disjoint rows of the binary sequence name the centres. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [Nonempty X] [CompactSpace X] {n : ℕ} {x y : X}

def unitRadius (n : ℕ) := (1:ℝ) / ((n:ℝ)+1)

theorem cover_centre (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] (n : ℕ) :
    ∃ F : Finset X, ∀ x, ∃ y : F, x ∈ closedBall y.val (unitRadius n) := by
  have r : 0 < unitRadius n := by unfold unitRadius;positivity
  obtain ⟨F,h⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => ball x (unitRadius n)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self r⟩)
  refine ⟨F,fun x => ?_⟩
  obtain ⟨y,d,e⟩ := mem_iUnion₂.mp (h (mem_univ x))
  exact ⟨⟨y,d⟩,ball_subset_closedBall e⟩

def centres (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] (n : ℕ) :=
  choose (cover_centre X n)

theorem selection (x : X) (n : ℕ) : ∃ y : centres X n, x ∈ closedBall y.val (unitRadius n) :=
  choose_spec (cover_centre X n) x

instance someCentre (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] (n : ℕ) :
    Nonempty ↥(centres X n) := ⟨choose (selection (Classical.choice (inferInstance : Nonempty X)) n)⟩

def lightRow {I : Type} (i : I) : I → Digit := fun j => if i = j then 1 else 0
theorem lit_row {I : Type} : Injective (lightRow (I:=I)) := by
  intro i j h
  by_contra b
  have := congrFun h j
  simp [lightRow,b] at this

def whichBall (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] (n : ℕ)
    (u : Hue) : ↥(centres X n) :=
  invFun lightRow (fun z : centres X n => u (Nat.pair n (Fintype.equivFin _ z).val))

theorem same_ball (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] (n : ℕ) (u : Hue) :
    ∀ᶠ v in 𝓝 u, whichBall X n v = whichBall X n u := by
  let f := fun u : Hue => fun z : centres X n => u (Nat.pair n (Fintype.equivFin _ z).val)
  have h : Continuous f := continuous_pi fun _ => continuous_apply _
  have o := (isOpen_discrete ({f u} : Set (↥(centres X n) → Digit))).preimage h
  exact (o.eventually_mem (show u ∈ _ from rfl)).mono fun v b =>
    congrArg (invFun lightRow) (show f v = f u from b)

theorem prescribed_balls (f : ∀ n, ↥(centres X n)) :
    ∃ u : Hue, ∀ n, whichBall X n u = f n := by
  let g := fun n t : ℕ => if (Fintype.equivFin _ (f n)).val = t then (1:Digit) else 0
  let u := fun k : ℕ => g k.unpair.1 k.unpair.2
  refine ⟨u,fun n => ?_⟩
  unfold whichBall
  have r : (fun z : centres X n => u (Nat.pair n (Fintype.equivFin _ z).val)) =
      lightRow (f n) := by
    funext z
    simp only [u,Nat.unpair_pair]
    by_cases h : f n = z <;> simp [g,lightRow,Fin.val_inj,h]
  rw [r,leftInverse_invFun lit_row _]
end
end Lens

#print axioms Lens.cover_centre
#print axioms Lens.selection
#print axioms Lens.lit_row
#print axioms Lens.same_ball
#print axioms Lens.prescribed_balls
