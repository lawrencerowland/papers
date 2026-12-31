import PinComplexity
/-! If the factor count ever stops increasing, a word with recurrent prefixes is periodic from the start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {s v : Dressed} {i j n k r d t u : ℕ} {g h a b : Hue}
variable {F : RowLabel → RowLabel}
variable {w : Word}

def stripAt (w : Word) (n t : ℕ) : Stretch w n :=
  ⟨fun i => w (t+i.val),t,fun _ => rfl⟩

def dropLast (v : Stretch w (n+1)) : Stretch w n :=
  ⟨fun i => v.val i.castSucc,startsAt v,fun i => where_seen v i.castSucc⟩

theorem shorter (w : Word) (n t : ℕ) :
    dropLast (stripAt w (n+1) t) = stripAt w n t := rfl

theorem shorten_onto (w : Word) (n : ℕ) :
    Surjective (dropLast (w:=w) (n:=n)) := by
  intro v
  refine ⟨stripAt w (n+1) (startsAt v),?_⟩
  exact Subtype.ext (funext fun i => (where_seen v i).symm)

theorem period_extension (a : Injective (dropLast (w:=w) (n:=n)))
    (e : stripAt w n t = stripAt w n 0) : ∀ j, w (t+j) = w j := by
  have g (d : ℕ) : stripAt w (n+1) (t+d) = stripAt w (n+1) d := by
    induction d with
    | zero => exact a e
    | succ d ih =>
      apply a
      rw [shorter,shorter]
      apply Subtype.ext
      funext i
      have h := congrFun (congrArg Subtype.val ih) i.succ
      change w (t+d+(i.val+1)) = w (d+(i.val+1)) at h
      change w (t+(d+1)+i.val) = w (d+1+i.val)
      rw [show t+(d+1)+i.val=t+d+(i.val+1) by omega,
        show d+1+i.val=d+(i.val+1) by omega]
      exact h
  intro j
  exact congrFun (congrArg Subtype.val (g j)) ⟨0,Nat.succ_pos _⟩

theorem period_found (h : Uniform w) (z : numberSeen w (n+1) ≤ numberSeen w n) :
    ∃ t > 0, ∀ j, w (t+j) = w j := by
  obtain ⟨_,a⟩ := h n
  obtain ⟨t,l,_,e⟩ := a 1
  have y := shorten_onto w n
  have d := (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨y,le_antisymm z (Fintype.card_le_of_surjective _ y)⟩
  refine ⟨t,l,period_extension d.1 ?_⟩
  apply Subtype.ext
  funext i
  exact (e _ i.isLt).trans (by rw [←Nat.zero_add i.val];rfl)
end
end Lens

#print axioms Lens.shorter
#print axioms Lens.shorten_onto
#print axioms Lens.period_extension
#print axioms Lens.period_found
