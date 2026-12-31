import TapeLight
/-! Simultaneous returns with an unoccupied data slot transfer to the tape for an entire compact comparison set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}
variable {K : Set Tape} {D : Shade} {O : Set Tape}

theorem tape_near (h : IsCompact K) (o : IsOpen O) (d : K ⊆ O) :
    ∃ k, ∃ U : Set Word, IsOpen U ∧ (∀ x ∈ K, x.val ∈ U) ∧
      ∀ x ∈ U, ∀ y : Tape, (∀ i < k, y.val i = x i) → y ∈ O := by
  choose n b using fun x : K => Orbit.neighbourhood o (d x.property)
  let B := fun x : K => PiNat.cylinder x.val.val (n x)
  have a (x) : IsOpen (B x) := PiNat.isOpen_cylinder _ _ _
  obtain ⟨I,e⟩ := h.elim_finite_subcover (fun x : K => (fun y : Tape => y.val) ⁻¹' B x)
    (fun x => (a x).preimage continuous_subtype_val)
    (fun y p => mem_iUnion.mpr ⟨⟨y,p⟩,PiNat.self_mem_cylinder _ _⟩)
  refine ⟨I.sup n,⋃ x ∈ I, B x,isOpen_iUnion (fun x => isOpen_iUnion (fun _ => a x)),?_,?_⟩
  · intro y p
    obtain ⟨x,w,f⟩ := mem_iUnion₂.mp (e p)
    exact mem_iUnion₂.mpr ⟨x,w,f⟩
  · intro x w y c
    obtain ⟨z,p,f⟩ := mem_iUnion₂.mp w
    exact b z y (fun i l => (c i (l.trans_le (Finset.le_sup (f:=n) p))).trans (f i l))

theorem transmitted (b : timed B (friend A s z '' D)) (d : IsCompact D) :
    Chorus.carries nextBit (beginTape B) (litTape A s z '' D) := by
  have q := d.image (lit_cont A s z)
  obtain ⟨_,g,u,rfl⟩ := b.2.1
  refine ⟨q.isClosed,⟨_,g,u,rfl⟩,fun O o e => ?_⟩
  obtain ⟨n,U,v,w,h⟩ := tape_near q o e
  let V := (fun x : State => stream x.val) ⁻¹' U
  have a : IsOpen V := v.preimage (stream_cont.comp continuous_subtype_val)
  have l : friend A s z '' D ⊆ V := by
    rintro _ ⟨c,j,rfl⟩
    exact w _ (mem_image_of_mem _ j)
  apply stretch
  apply (b.2.2 _ a l n).weaken
  rintro t ⟨⟨p',m,f⟩,r,t'⟩
  have z' (x : State) (y : Tape) (b : y.val = stream x.val) (g : step^[t] x ∈ V) :
      nextBit^[5*t] y ∈ O := by
    refine h _ g _ (fun i j => ?_)
    dsimp only
    rw [nextBit,Orbit.evaluate,b,ahead]
    exact stream_shift _ r t' j
  refine ⟨by omega,z' (start B) _ rfl m,?_⟩
  rintro _ ⟨c,e,rfl⟩
  exact z' (friend A s z c) _ rfl (f _ (mem_image_of_mem _ e))
end
end Lens

#print axioms Lens.tape_near
#print axioms Lens.transmitted
