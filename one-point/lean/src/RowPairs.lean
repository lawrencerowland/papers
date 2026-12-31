import RowMachine
/-! The pins meet the start. Every pin is separated from every other mark, and the endpoint is separated from the start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}
variable {s v w : Dressed} {A B : Dressed → Dressed} {d : ℕ}

theorem row_advance (y : Dressed) (t i : ℕ) :
    (rowStep^[t] (rowInit y)).val i = sequenceOf y (t+i) := by
  rw [row_step,rowShift_at]
  rfl

theorem pin_meets (i : ℕ) : meetAt rowStep (rowInit (bare seedLabel)) (rowInit (bare (pin i))) := by
  let f (y : Dressed) (j : ℕ) (p : RowState → RowState) := (p (rowInit y)).val j
  have r : ∀ y j, Continuous (f y j) := fun y j =>
    (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply (rowInit y)))
  let C (n : ℕ) := envelope rowStep ∩
    {p | ∀ j < n, f (bare seedLabel) j p = f (bare (pin i)) j p}
  have a : ∀ n, IsClosed (C n) := by
    intro n
    apply (envelope_closed _).inter
    simp only [setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (r _ j) (r _ j)
  have b : ∀ n, C (n+1) ⊆ C n := fun n _ h =>
    ⟨h.1,fun j u => h.2 j (u.trans (Nat.lt_succ_self n))⟩
  have d : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨t,_,w⟩ := seq_merge i n
    exact ⟨_,time_in _ t,fun j u => (row_advance _ t j).trans
      ((w j u).trans (row_advance _ t j).symm)⟩
  obtain ⟨p,c⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C b d (a 0).isCompact a
  have k := mem_iInter.mp c
  exact ⟨p,(k 0).1,Subtype.ext (funext fun j => (k (j+1)).2 j (Nat.lt_succ_self _))⟩

theorem row_distinct (e : s.1.1 = v.1.1) (h : meetAt rowStep (rowInit s) (rowInit v)) :
    s.1.2.1 = v.1.2.1 := by
  let c (x : RowState) := (x.val 0).1.2.1
  have u : Continuous c := continuous_fst.comp
    (continuous_snd.comp (continuous_fst.comp ((continuous_apply _).comp continuous_subtype_val)))
  have a : envelope rowStep ⊆ {p | c (p (rowInit s)) - c (p (rowInit v)) = s.1.2.1 - v.1.2.1} := by
    apply closure_minimal _ (isClosed_eq
      ((u.comp (continuous_apply (rowInit s))).sub (u.comp (continuous_apply (rowInit v)))) continuous_const)
    rintro _ ⟨t,rfl⟩
    simp only [mem_setOf_eq,mem_preimage,comp_apply,c,row_advance,Nat.add_zero]
    obtain ⟨F,b,_,k⟩ := ground (tiles_work t t)
    unfold sequenceOf
    rw [k,k]
    exact b.colour _ _ e
  obtain ⟨p,g,q⟩ := h
  have m := a g
  simp only [mem_setOf_eq,q,sub_self] at m
  exact sub_eq_zero.mp m.symm

theorem row_distal (a : lastDiff k s.1.2.2 v.1.2.2) :
    ¬ meetAt rowStep (rowInit s) (rowInit v) := by
  let c (x : RowState) := (x.val 0).1.2.2 k
  have u : Continuous c := (continuous_apply k).comp (continuous_snd.comp
    (continuous_snd.comp (continuous_fst.comp ((continuous_apply _).comp continuous_subtype_val))))
  have l : envelope rowStep ⊆ {p | c (p (rowInit s)) - c (p (rowInit v)) ≠ 0} := by
    apply closure_minimal _ (IsClosed.preimage
      ((u.comp (continuous_apply (rowInit s))).sub (u.comp (continuous_apply (rowInit v))))
      (isClosed_discrete ({0}ᶜ : Set Digit)))
    rintro _ ⟨t,rfl⟩
    simp only [mem_setOf_eq,mem_preimage,comp_apply,c,row_advance,Nat.add_zero]
    obtain ⟨F,b,_,r⟩ := ground (tiles_work t t)
    unfold sequenceOf
    rw [r,r]
    exact sub_ne_zero.mpr (b.last _ _ _ a).1
  rintro ⟨p,g,q⟩
  have m := l g
  simp [q] at m
end
end Lens

#print axioms Lens.row_advance
#print axioms Lens.pin_meets
#print axioms Lens.row_distinct
#print axioms Lens.row_distal
