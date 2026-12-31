import TwoTracks
/-! A total family of lists can use the unmodified lamp. Every comparison set recovers the right input and a whole successful list over that input. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {j : P → Baire}
variable {R : Set (P × (ℕ → X))} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape} {K : Set Tape} {V : Set Hue} {y : ℕ → X}

def labelSet (j : P → Baire) (q : P) (K : Set Tape) :=
  {y ∈ K | identityOf y = graphOf (j q) ∧ screen y ∈ hiddenColours}

def labelledLists (j : P → Baire) (u : P → Tape) (c : Hue → X) (R : Set (P × (ℕ → X))) :=
  (∀ q K, K ⊆ torch → Chorus.carries nextBit (u q) K →
    ∃ y, (q,y) ∈ R ∧ range y ⊆ decoded c '' labelSet j q K) ∧
  (∀ q H, (q,c ∘ H) ∈ R →
    ∃ g : Hue → Tape, Continuous g ∧ (∀ z, screen (g z) = tracks (graphOf (j q)) z) ∧
    range g ⊆ torch ∧ ∀ V, IsClosed V → range H ⊆ V → Chorus.carries nextBit (u q) (g '' V))

theorem reread {q : P} {H : Album} (s : (q,c ∘ H) ∈ R)
    (d : spanOf (tracks (graphOf (j q)) ∘ H) ⊆ screen '' K) :
    ∃ y, (q,y) ∈ R ∧ range y ⊆ decoded c '' labelSet j q K := by
  refine ⟨c ∘ H,s,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨z,b,w⟩ := d (begins _ n)
  change screen z = tracks _ (H n) at w
  exact ⟨z,⟨b,by rw [identityOf,w,track_left],⟨(graphOf (j q),H n),w.symm⟩⟩,by rw [decoded,w,track_right];rfl⟩

theorem labelled_lists [PolishSpace P] [T2Space X] (v : Continuous j) (w : Injective j)
    (h : Continuous c) (d : Surjective c) (a : AnalyticSet R) (l : ∀ x, ∃ y, (x,y) ∈ R) :
    ∃ u : P → Tape, Continuous u ∧ (∀ q, u q ∈ board) ∧ labelledLists j u c R := by
  have E := (a.preimage (proposal_cont h)).image_of_continuous (attach_cont v)
  obtain ⟨u,b,t,r,e⟩ := direct_tape v w E
  refine ⟨u,b,t,?_,?_⟩
  · intro x K p m
    rcases (r x (screen '' K)).mp ⟨K,p,m,Subset.rfl⟩ with g|⟨H,⟨⟨o,J⟩,s,f⟩,k⟩
    · obtain ⟨y,s⟩ := l x
      choose H q using fun i => d (y i)
      have f : c ∘ H = y := funext q
      exact reread (H:=H) (by rwa [f]) (by rw [g];exact subset_univ _)
    · change (o,tracks (graphOf (j o)) ∘ J) = (x,H) at f
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
      exact reread (H:=J) s k
  · intro x H h
    obtain ⟨g,b,z,l,m⟩ := e x (tracks (graphOf (j x)) ∘ H) ⟨(x,H),h,rfl⟩
    have r : Continuous (tracks (graphOf (j x))) := tracks_cont continuous_const continuous_id
    refine ⟨g ∘ tracks (graphOf (j x)),b.comp r,fun _ => z _,
      range_subset_iff.mpr fun _ => l (mem_range_self _),?_⟩
    intro V d f
    rw [image_comp]
    have p := (d.isCompact.image r).isClosed
    refine m _ p (closure_minimal ?_ p)
    rw [range_comp]
    exact image_mono f
end
end Lens

#print axioms Lens.reread
#print axioms Lens.labelled_lists
