import JointUpper
/-! Use a second component to keep even repeated output values distinct. Finite generators pay their stated cost. Unrestricted generators have infinitely many distinguishable points. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}
variable [Layout] {f : Hue → X × Hue} {u : P → Tape} {b : Word} {K : Set Tape}

def numbered (y : ℕ → X) : ℕ → X × Hue := fun i => (y i,dot i)
def numberedTuple (x : Fin (n+1) → X) : Fin (n+1) → X × Hue := fun i => (x i,dot i.val)

def pricePart (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) :
    ℕ → Set (P × (ℕ → X × Hue))
  | 0 => (fun p => (p.1,numbered p.2)) '' S
  | n+1 => (fun p : P × (Fin (n+1) → X) => (p.1,cyclical (numberedTuple p.2))) ''
      {p | (p.1,cyclical p.2) ∈ F n}

def priced (S : Set (P × (ℕ → X))) (F : ℕ → Set (P × (ℕ → X))) := ⋃ i, pricePart S F i

theorem priced_analytic [PolishSpace X] [PolishSpace P] (a : jointLaw S F) :
    AnalyticSet (priced S F) := by
  apply AnalyticSet.iUnion
  rintro (_|n)
  · exact a.1.image_of_continuous
      (continuous_fst.prod_mk (continuous_pi fun i =>
        ((continuous_apply i).comp continuous_snd).prod_mk continuous_const))
  · have h : Continuous (fun p : P × (Fin (n+1) → X) => (p.1,cyclical p.2)) :=
      continuous_fst.prod_mk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
    exact ((a.2.2.2.2 n).1.preimage h).image_of_continuous
      (continuous_fst.prod_mk (continuous_pi fun _ =>
        ((continuous_apply _).comp continuous_snd).prod_mk continuous_const))

theorem priced_total [Nonempty X] [SecondCountableTopology X] (a : jointLaw S F) (q : P) :
    ∃ z, (q,z) ∈ priced S F := by
  obtain ⟨y,h⟩ := exists_dense_seq X
  exact ⟨numbered y,mem_iUnion.mpr ⟨0,⟨(q,y),a.2.1 q y h.closure_range,rfl⟩⟩⟩

theorem price_cases {z : ℕ → X × Hue} (a : (q,z) ∈ priced S F) :
    (∃ y, (q,y) ∈ S ∧ z = numbered y) ∨
    ∃ n, ∃ x : Fin (n+1) → X, (q,cyclical x) ∈ F n ∧ z = cyclical (numberedTuple x) := by
  obtain ⟨k,e⟩ := mem_iUnion.mp a
  cases k with
  | zero =>
      obtain ⟨⟨p,y⟩,h,l⟩ := e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
      exact Or.inl ⟨y,h,rfl⟩
  | succ n =>
      obtain ⟨⟨p,x⟩,h,l⟩ := e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
      exact Or.inr ⟨n,x,h,rfl⟩

theorem present_tuple {x : Fin (n+1) → X} (a : (q,cyclical x) ∈ F n) :
    (q,cyclical (numberedTuple x)) ∈ priced S F :=
  mem_iUnion.mpr ⟨n+1,⟨(q,x),a,rfl⟩⟩

theorem present_all (a : (q,y) ∈ S) (F : ℕ → Set (P × (ℕ → X))) :
    (q,numbered y) ∈ priced S F := mem_iUnion.mpr ⟨0,⟨(q,y),a,rfl⟩⟩
end
end Lens

#print axioms Lens.priced_analytic
#print axioms Lens.priced_total
#print axioms Lens.price_cases
#print axioms Lens.present_tuple
#print axioms Lens.present_all
