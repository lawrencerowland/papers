import TwoChunks
/-! An explicit near-linear upper bound at every length. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {s v : Dressed} {i j n k r d t u : ℕ} {g h a b : Hue}
variable {F : RowLabel → RowLabel}
variable {w : Word}

abbrev Stretch (w : Word) (n : ℕ) :=
  {v : Fin n → Bool // ∃ t : ℕ, ∀ i, v i = w (t+i.val)}

def numberSeen (w : Word) (n : ℕ) := Fintype.card (Stretch w n)

def startsAt (v : Stretch w n) := choose v.property

theorem where_seen (v : Stretch w n) (i : Fin n) :
    v.val i = w (startsAt v+i.val) := choose_spec v.property i

theorem summary_size (r : ℕ) : Fintype.card (BitLabel r) = 2^(2+r) := by
  simp only [BitLabel,Chips,Digit,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,ZMod.card,Fintype.card_fin,pow_add]
  ring

theorem count_windows (l : n ≤ 2^k) (b : k ≤ r*r) :
    numberSeen pinWord n ≤ 2^(k+4+2*r) := by
  have a : Injective (fun v : Stretch pinWord n => windowCode k r (startsAt v)) := by
    intro v u e
    apply Subtype.ext
    funext i
    rw [where_seen,where_seen]
    exact same_window e b (i.isLt.trans_le l)
  refine (Fintype.card_le_of_injective _ a).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,summary_size,
    ←pow_add,←pow_add]
  congr 1
  omega
end
end Lens

#print axioms Lens.where_seen
#print axioms Lens.summary_size
#print axioms Lens.count_windows
