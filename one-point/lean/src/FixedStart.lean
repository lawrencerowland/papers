import UniversalDial
/-! The target family can be fixed once. For any analytic set of dial values a single starting point suffices. The minimum in the closure stays two, and no target contains a carrier. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}

def twoForAll (O : Hue → Set Tape) (x : Tape) :=
  ∀ z, ¬ Chorus.found nextBit x (O z) ∧ finiteTest nextBit x (closure (O z)) 1 ∧
    ¬finiteTest nextBit x (closure (O z)) 0

theorem arbitrary_date_column (D : Shade) (b : AnalyticSet D) :
    dialLaw priceTwo ((Prod.snd : Baire × Hue → Hue) ⁻¹' D) := by
  have h := coherent_two
  refine ⟨b.preimage continuous_snd,fun z => ⟨h.insideAnalytic,?_,h.closedAnalytic,
    h.costAnalytic,h.edgeAnalytic,h.costUp,h.edgeUp,empty_subset _,subset_univ _,
    h.costInside,h.costEdge,h.edgeClosed,empty_subset _⟩⟩
  exact b.preimage (continuous_const (y:=z))

theorem single_setting {O : Hue → Set Tape} (h : allDials O) (b : AnalyticSet D) :
    ∃ x ∈ board, twoForAll O x ∧ ∀ z, Diary nextBit x (O z) ∈ central ↔ z ∈ D := by
  obtain ⟨u,_,_,s,w⟩ := (h (continuous_id (X:=Baire)) injective_id _ _).mp
    (arbitrary_date_column D b)
  let q : Baire := fun _ => 0
  exact ⟨_,s q,fun z => ⟨fun g => ((w z).inside q).mp g,
    ((w z).edgeCost q 1).mpr (mem_univ _),fun g => ((w z).edgeCost q 0).mp g⟩,
    fun z => (w z).dates q⟩

theorem dial_inj {O : Hue → Set Tape} (w : allDials O) : Injective O := by
  intro z y e
  obtain ⟨x,_,_,a⟩ := single_setting w (D:={z}) isClosed_singleton.analyticSet
  have b := (a z).mpr (mem_singleton _)
  rw [e] at b
  exact Eq.symm ((a y).mp b)

theorem paint_cont : Continuous paintWord :=
  continuous_pi fun _ => (show Continuous printBit from continuous_of_discreteTopology).comp
    (continuous_apply _)

theorem paint_inj : Injective paintWord := by
  intro x y b
  funext n
  have d : printBit (x n) = printBit (y n) := congrFun b n
  cases e : x n <;> cases v : y n <;> simp [e,v,printBit] at d ⊢

theorem one_complete_start {O : Hue → Set Tape} (w : allDials O) :
    ∃ x ∈ board, twoForAll O x ∧ AnalyticComplete {z : Word |
      Diary nextBit x (O (paintWord z)) ∈ central} := by
  obtain ⟨x,s,t,h⟩ := single_setting w (upper.image_of_continuous paint_cont)
  refine ⟨x,s,t,?_⟩
  have e : {z : Word | Diary nextBit x (O (paintWord z)) ∈ central} = DC := by
    ext z
    exact (h _).trans ⟨fun ⟨q,t,e⟩ => paint_inj e ▸ t,fun t => mem_image_of_mem _ t⟩
  rw [e]
  exact central_complete

end
end Lens

#print axioms Lens.arbitrary_date_column
#print axioms Lens.single_setting
#print axioms Lens.dial_inj
#print axioms Lens.paint_cont
#print axioms Lens.paint_inj
#print axioms Lens.one_complete_start
