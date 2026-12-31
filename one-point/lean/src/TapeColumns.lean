import TapeFilters
/-! Exact classification for all clopen tests on the binary subshift. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set State} {W : Dates} {D : Set Hue}
variable {F : ℕ → Set P} {E : Shade → Set P}

theorem tape_order {D : Set Tape} (w : D ⊆ strip) (a : requests nextBit torch screen D E) :
    obeys E := by
  obtain ⟨f,_,v,b⟩ := a
  refine ⟨fun x => (b x _ isClopen_univ).mp ?_,fun x h => ?_,?_⟩
  · rw [preimage_univ,inter_univ,(w (v x)).2]
    exact torch_day
  · obtain ⟨Y,_,_,_,T,_,m,y,V,o,r,s⟩ := (b x _ isClopen_empty).mpr h
    obtain ⟨t,p',l⟩ := m y V o ⟨y,r⟩
    exact (s t p' l).2.2
  · intro U V o q d x e
    apply (b x V q).mp
    obtain ⟨Y,t,c,m,T,r,g,y,Z,p',l,u⟩ := (b x U o).mpr e
    refine ⟨Y,t,c,m,T,r,g,y,Z,p',l,fun i a s => ?_⟩
    have h := u i a s
    exact ⟨a,h.2.1,d h.2.2⟩

theorem tape_columns [PolishSpace P] {D : Set Tape} (a : requests nextBit torch screen D E) :
    columns E := by
  obtain ⟨f,c,_,b⟩ := a
  intro V o
  have e : E V = {x | Diary nextBit (f x) (screened V) ∈ central} := Set.ext fun x => (b x V o).symm
  rw [e]
  exact observable (torch_clopen.inter (o.preimage screen_cont)) continuous_next c

theorem complete_tape [PolishSpace P] {j : P → Baire} (u : Continuous j) (v : Injective j)
    {D : Set Tape} (a : board ⊆ D) (b : D ⊆ strip) (E : Shade → Set P) :
    requests nextBit torch screen D E ↔ obeys E ∧ columns E := by
  constructor
  · exact fun h => ⟨tape_order b h,tape_columns h⟩
  · rintro ⟨r,h⟩
    obtain ⟨g,c,w⟩ := program u v h
    exact ⟨_,begin_cont.comp c,fun x => a (mem_range_self (g x)),fun x _ => tape_correct r x (w x)⟩


end
end Lens

#print axioms Lens.tape_order
#print axioms Lens.tape_columns
#print axioms Lens.complete_tape
