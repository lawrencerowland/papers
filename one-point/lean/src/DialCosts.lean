import EntryAnalytic
/-! Necessary conditions for every ordinary column and every finite entry column, jointly in the input and the dial. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P} {B : ℕ → Set (P × Hue)}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}

structure dialCostLaw (a : Profile P) (R : Set (P × Hue)) (B : ℕ → Set (P × Hue)) : Prop where
  base : dialLaw a R
  analytic : ∀ n, AnalyticSet (B n)
  increase : Monotone B
  includes : ∀ n q z, q ∈ a.cost n → (q,z) ∈ B n
  below : ∀ n q z, (q,z) ∈ B n → q ∈ a.edgeCost n
  succeeds : ∀ n, B n ⊆ R
  first : ∀ q z, q ∈ a.edgeCost 0 → (q,z) ∈ B 0

def showsDialCosts (T : X → X) (O : Hue → Set X) (f : P → X)
    (a : Profile P) (R : Set (P × Hue)) (B : ℕ → Set (P × Hue)) :=
  (∀ z, showsProfile T (O z) f (atDial a R z)) ∧
  ∀ n q z, entryCost T (f q) (O z) n ↔ (q,z) ∈ B n

theorem required_costs [CompactSpace X] [PolishSpace X] [PolishSpace P]
    (c : Continuous T) (m : Minimal T) (v : Continuous f)
    (o : jointLight O) (s : showsDialCosts T O f a R B) : dialCostLaw a R B := by
  have u (z) : IsOpen (O z) := IsOpen.preimage
    (show Continuous (fun x : X => (z,x)) from continuous_const.prod_mk continuous_id) o
  constructor
  · exact necessary_dial c m v o s.1
  · intro n
    let W (b : P × Hue) := O b.2
    have w : IsOpen {d : (P × Hue) × X | d.2 ∈ W d.1} := IsOpen.preimage
      (continuous_fst.snd.prod_mk continuous_snd) o
    have j : B n = {d : P × Hue | entryCost T (f d.1) (W d) n} :=
      Set.ext fun _ => (s.2 _ _ _).symm
    rw [j]
    exact entry_analytic c m w (v.comp continuous_fst) n
  · rintro n k h ⟨q,z⟩ b
    exact (s.2 _ _ _).mp (entry_up h ((s.2 _ _ _).mpr b))
  · exact fun n q z b => (s.2 n q z).mp (entry_from_inside (((s.1 z).cost q n).mpr b))
  · exact fun n q z b => ((s.1 z).edgeCost q n).mp (entry_lower ((s.2 n q z).mpr b))
  · rintro n ⟨q,z⟩ b
    exact ((s.1 z).dates q).mp (entry_passes c (u z) ((s.2 n q z).mpr b))
  · intro q z b
    exact (s.2 0 q z).mp ((entry_first m (u z)).mpr (((s.1 z).edgeCost q 0).mpr b))
end
end Lens

#print axioms Lens.required_costs
