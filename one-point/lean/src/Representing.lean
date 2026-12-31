import HalfLight
/-! A coded family of legal lists can serve as the complete set of generators, with arbitrary compact lifts. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {j : P → Baire}
variable {R : Set (P × (ℕ → X))} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape} {K : Set Tape} {V : Set Hue} {y : ℕ → X}

def realisesLists (u : P → Tape) (c : Hue → X) (R : Set (P × (ℕ → X))) :=
  (∀ q K, allowHalf (u q) K → ∃ y, (q,y) ∈ R ∧ range y ⊆ outputOf c '' K) ∧
  (∀ q H, (q,c ∘ H) ∈ R →
    ∃ g : Hue → Tape, Continuous g ∧ (∀ z, screen (g z) = frameZero z) ∧
    ∀ V, IsClosed V → range H ⊆ V → allowHalf (u q) (g '' V))

theorem represented [PolishSpace P] [T2Space X] (v : Continuous j) (w : Injective j)
    (h : Continuous c) (a : AnalyticSet R) :
    ∃ u : P → Tape, Continuous u ∧ (∀ q, u q ∈ board) ∧ realisesLists u c R := by
  obtain ⟨u,b,t,r,e⟩ := direct_tape v w (translated_analytic a h)
  refine ⟨u,b,t,?_,?_⟩
  · intro x K l
    have d : available nextBit torch screen (u x) (screen '' K) :=
      ⟨_,fun _ q => (l.1 q).1,l.2,Subset.rfl⟩
    rcases (r _ _).mp d with g|⟨H,⟨⟨o,J⟩,s,m⟩,k⟩
    · apply (lower_proper _).elim
      exact Subset.antisymm (subset_univ _) (g ▸ show screen '' K ⊆ lowerHalf from
        image_subset_iff.mpr fun _ p => (l.1 p).2)
    · change (o,frameZero ∘ J) = (x,H) at m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj m
      refine ⟨c ∘ J,s,?_⟩
      rintro _ ⟨n,rfl⟩
      obtain ⟨y,p,m⟩ := k (begins _ n)
      exact ⟨y,p,by rw [outputOf,m];rfl⟩
  · intro x H h
    have f : (x,frameZero ∘ H) ∈ translated R c := ⟨(x,H),h,rfl⟩
    obtain ⟨g,b,z,l,m⟩ := e _ _ f
    refine ⟨g ∘ frameZero,b.comp frame_cont,fun _ => z _,fun V d j => ⟨?_,?_⟩⟩
    · rintro _ ⟨k,_,rfl⟩
      exact ⟨l (mem_range_self _),show screen (g (frameZero k)) ∈ lowerHalf by rw [z _];rfl⟩
    · rw [image_comp]
      have p := (d.isCompact.image frame_cont).isClosed
      refine m _ p (closure_minimal ?_ p)
      rw [range_comp]
      exact image_mono j

theorem realise_closed (a : realisesLists u c R) (b : (q,y) ∈ R)
    (v : IsClosed V) (d : range y ⊆ c '' V) :
    ∃ g : Hue → Tape, Continuous g ∧ (∀ z, screen (g z) = frameZero z) ∧
      (∀ z, outputOf c (g z) = c z) ∧ allowHalf (u q) (g '' V) := by
  choose H r l using fun i => d (mem_range_self i)
  have e : c ∘ H = y := funext l
  obtain ⟨g,f,p,w⟩ := a.2 q H (e.symm ▸ b)
  exact ⟨g,f,p,fun z => by rw [outputOf,p z,unframe],w _ v (range_subset_iff.mpr r)⟩
end
end Lens

#print axioms Lens.represented
#print axioms Lens.realise_closed
