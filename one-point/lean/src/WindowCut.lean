import WindowLevels
/-! Each layer reads one clopen rule. The two fixed rules determine both traces on the cut for every setting of the dial. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}
variable {D E : Shade}
variable {M N : Shade} {F : ℕ → Shade}

theorem layer_unique (g : StrictMono r) (b : x ∈ layer r n) (v : x ∈ layer r m) : n = m := by
  rcases lt_trichotomy n m with e|e|e
  · exact (b.2.2 (cut_down (g.monotone e) v.2.1)).elim
  · exact e
  · exact (v.2.2 (cut_down (g.monotone e) b.2.1)).elim

theorem layer_at (g : StrictMono r) (d : D ∩ E ⊆ M) (b : x ∈ layer r n) :
    x ∈ dialLamp r D E M ↔ x ∈ screened (dialRule D E M n) := by
  refine ⟨?_,fun u => Or.inr (mem_iUnion.mpr ⟨n,b,u⟩)⟩
  rintro (a|a)
  · exact ⟨a.1,inside_rule d n a.2⟩
  obtain ⟨m,v,h⟩ := mem_iUnion.mp a
  obtain rfl := layer_unique g b v
  exact h

theorem closure_at (g : StrictMono r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (b : x ∈ layer r n) (h : x ∈ closure (dialLamp r D E M)) :
    x ∈ screened (dialRule D E M n) :=
  closure_minimal (show layer r n ∩ dialLamp r D E M ⊆ screened (dialRule D E M n)
    from fun _ q => (layer_at g d q.1).mp q.2) (screen_closed_open (rule_clopen a e _ _)).1
    ((layer_clopen _ _).2.inter_closure ⟨b,h⟩)

theorem fixed_in (r : ℕ → ℕ) (u : ∀ n ∈ I, dialRule D E M n = N) :
    layers r I ∩ screened N ⊆ dialLamp r D E M := by
  rintro y ⟨g,h⟩
  obtain ⟨n,a,b⟩ := mem_iUnion₂.mp g
  exact Or.inr (mem_iUnion.mpr ⟨n,b,by rw [u n a];exact h⟩)

theorem fixed_inside (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (f : IsClopen N) (l : I.Infinite)
    (u : ∀ n ∈ I, dialRule D E M n = N)
    (b : x ∈ litCut) (h : x ∈ interior (closure (dialLamp r D E M))) :
    x ∈ screened N := by
  by_contra z
  have o : IsOpen (interior (closure (dialLamp r D E M)) ∩ (screened N)ᶜ) :=
    isOpen_interior.inter (screen_closed_open f).1.isOpen_compl
  obtain ⟨y,⟨v,q⟩,p⟩ := mem_closure_iff.mp (g.2.2.1 _ l b) _ o ⟨h,z⟩
  obtain ⟨n,t,w⟩ := mem_iUnion₂.mp p
  apply q
  rw [←u _ t]
  exact closure_at g.2.1 a e d w (interior_subset v)

theorem window_initial (r : ℕ → ℕ) (D E M : Shade) (b : x ∈ alignedStarts) :
    x ∈ dialLamp r D E M ↔ x ∈ screened (D ∩ E) := by
  refine ⟨?_,Or.inl⟩
  rintro (h|h)
  · exact h
  obtain ⟨n,l,_⟩ := mem_iUnion.mp h
  exact (l.2.2 (mem_iInter.mp b _)).elim

theorem fixed_limit (g : largeSteps r) (f : IsClopen N) (l : I.Infinite)
    (u : ∀ n ∈ I, dialRule D E M n = N)
    (b : x ∈ alignedStarts) (h : x ∈ screened N) : x ∈ closure (dialLamp r D E M) := by
  have q := (screen_closed_open f).2.inter_closure
    (show x ∈ screened N ∩ closure (layers r I) from ⟨h,g.2.2.1 _ l ⟨h.1,b⟩⟩)
  rw [inter_comm] at q
  exact closure_mono (fixed_in _ u) q

theorem window_limit (g : largeSteps r) (a : IsClopen D) (e : IsClopen E) (M : Shade)
    (b : x ∈ alignedStarts) :
    x ∈ closure (dialLamp r D E M) ↔ x ∈ screened (D ∪ E) := by
  refine ⟨fun h => closure_minimal (window_bound _ _ _ _) (screen_closed_open (a.union e)).1 h,?_⟩
  rintro ⟨l,h|h⟩
  · exact fixed_limit g a (share_infinite 0) (fun _ v => rule_left v _ _ _) b ⟨l,h⟩
  · exact fixed_limit g e (share_infinite 1) (fun _ v => rule_right v _ _ _) b ⟨l,h⟩

end
end Lens

#print axioms Lens.layer_unique
#print axioms Lens.layer_at
#print axioms Lens.closure_at
#print axioms Lens.fixed_in
#print axioms Lens.fixed_inside
#print axioms Lens.window_initial
#print axioms Lens.fixed_limit
#print axioms Lens.window_limit
