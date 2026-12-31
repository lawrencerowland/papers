import LabelsRemain
/-! The settings are distinguishable, and every closed lift of every legally recorded output has a homeomorphic carrying copy. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {j : P → Baire}
variable {R : Set (P × (ℕ → X))} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape} {K : Set Tape} {V : Set Hue} {y : ℕ → X}

theorem on_track (a : labelledLists j u c R) (b : (q,y) ∈ R)
    (v : IsClosed V) (d : range y ⊆ c '' V) :
    ∃ g : Hue → Tape, Continuous g ∧ LeftInverse (rightTrack ∘ screen) g ∧
      (∀ z, identityOf (g z) = graphOf (j q)) ∧ (∀ z, decoded c (g z) = c z) ∧
      range g ⊆ torch ∧ Chorus.carries nextBit (u q) (g '' V) := by
  choose H r l using fun i => d (mem_range_self i)
  have e : c ∘ H = y := funext l
  obtain ⟨g,f,p,s,w⟩ := a.2 q H (e.symm ▸ b)
  exact ⟨g,f,fun z => by rw [comp_apply,p z,track_right],fun z => by rw [identityOf,p z,track_left],
    fun z => by rw [decoded,p z,track_right],s,w _ v (range_subset_iff.mpr r)⟩

theorem distinguish (a : labelledLists j u c R) (w : Injective j)
    (s : Surjective c) (l : ∀ q, ∃ y, (q,y) ∈ R) : Injective u := by
  intro x y h
  obtain ⟨z,r⟩ := l x
  obtain ⟨g,_,_,b,_,m,e⟩ :=
    on_track a r isClosed_univ (by rw [image_univ,s.range_eq];exact subset_univ _)
  rw [h] at e
  obtain ⟨v,_,d⟩ := a.1 y _ ((image_subset_range _ _).trans m) e
  obtain ⟨_,⟨⟨p,_,rfl⟩,t⟩,_⟩ := d (mem_range_self 0)
  exact w (graph_inj ((b p).symm.trans t.1))

theorem keep_label [T2Space X] (a : labelledLists j u c R) (h : Continuous c)
    (b : K ⊆ torch) (r : Chorus.carries nextBit (u q) K) :
    ∃ y, (q,y) ∈ R ∧ closure (range y) ⊆ decoded c '' labelSet j q K := by
  obtain ⟨y,w,e⟩ := a.1 _ K b r
  have g : Continuous identityOf := left_cont.comp screen_cont
  have l : IsClosed (labelSet j q K) := r.1.inter
    ((isClosed_eq g continuous_const).inter (hidden_closed.preimage screen_cont))
  exact ⟨y,w,closure_minimal e (l.isCompact.image (decode_cont h)).isClosed⟩

theorem drop_label (j : P → Baire) (q : P) (K : Set Tape) (c : Hue → X) :
    decoded c '' labelSet j q K ⊆ decoded c '' K := image_mono (fun _ d => d.1)
end
end Lens

#print axioms Lens.on_track
#print axioms Lens.distinguish
#print axioms Lens.keep_label
#print axioms Lens.drop_label
