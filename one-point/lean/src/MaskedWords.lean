import DistinctDials
/-! Work with possible masks and shifts without assuming that the marks were supplied by the construction. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}
variable {c d e : Hue × Hue} {O : Set Tape}

def dress (u : Tag) (c : Hue × Hue) : Reel :=
  fun i => turn (if i = 0 then 0 else c.1 (rank i)) c.2 (reel u i)

def present (K : Set Tape) (u : Tag) (c : Hue × Hue) :=
  stream (dress u c) ∈ Subtype.val '' K

theorem dress_cont : Continuous (fun q : Tag × Hue × Hue => dress q.1 q.2) := by
  refine continuous_pi fun i => ?_
  have a : Continuous (fun q : Tag × Hue × Hue => reel q.1 i) :=
    ((continuous_apply i).comp reel_cont).comp continuous_fst
  have b : Continuous (fun q : Tag × Hue × Hue =>
      if i = 0 then (0 : Digit) else q.2.1 (rank i)) := by
    by_cases l : i = 0
    · simp only [if_pos l];exact continuous_const
    · simp only [if_neg l];exact (continuous_apply _).comp continuous_snd.fst
  exact a.fst.prod_mk ((a.snd.fst.add b).prod_mk (a.snd.snd.add continuous_snd.snd))

theorem undressed (B : Bank) (s : Word) (z g : Hue) :
    present K (lit B s z) (0,g-z) ↔ litTape B s z g ∈ K := by
  have l : dress (lit B s z) (0,g-z) = copyOf B s z g := by
    funext i
    simp [dress,copyOf]
  rw [present,l]
  change (litTape B s z g).val ∈ Subtype.val '' K ↔ _
  exact Subtype.val_injective.mem_set_image

theorem selected_tag (h : tapeWorks A K) (b : present K u c) :
    u.1 = true ∧ ∃ i, certified u.2.1 u.2.2.1 i := by
  obtain ⟨y,a,v⟩ := b
  have r := (lit_now v 0).mp (h.1 a)
  rw [dress,at_zero] at r
  have m : u.1 = true := r.1
  refine ⟨m,?_⟩
  rcases u with ⟨d,B,s,z⟩
  change d = true at m
  subst d
  apply keep_choosing (z:=z) (f:=c.1) (C:=∅) (lamp_only (read_tape h))
  intro t p'
  have q : nextBit^[5*t] y ∈ torch := by
    rcases p' with rfl|q
    · exact h.1 a
    · exact q.2.2 y a
  have e := (lit_now v _).mp q
  refine ⟨e.1,or_iff_not_imp_left.mpr fun w => ?_,fun _ _ => mem_univ _⟩
  simpa only [dress,turn,if_neg w,lit] using e.2
end
end Lens

#print axioms Lens.dress_cont
#print axioms Lens.undressed
#print axioms Lens.selected_tag
