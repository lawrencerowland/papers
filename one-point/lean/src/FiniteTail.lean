import InspectTheRow
/-! When the last digit of disagreement is finite, a return idempotent fixing the zero tail also fixes its finite changes. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {s : Dressed} {t : ℕ}
variable {g h : Hue} {i j k n : ℕ} {U V : Set RowState}

def spine (g : Hue) := rowInit (bare (fibreLabel g))
def tailAt (y : RowState) := (y.val 0).1.2.2

theorem spine_cont : Continuous spine :=
  rowInit_cont.comp (bare_cont.comp
    (continuous_const.prod_mk (continuous_const.prod_mk continuous_id)))

theorem tailAt_cont : Continuous tailAt :=
  continuous_snd.comp (continuous_snd.comp
    (continuous_fst.comp ((continuous_apply _).comp continuous_subtype_val)))

theorem last_or_same (l : ∀ j > k, g j = h j) : g = h ∨ ∃ i ≤ k, lastDiff i g h := by
  by_cases b : ∃ j ≤ k, g j ≠ h j
  · let F := (Finset.range (k+1)).filter fun j => g j ≠ h j
    obtain ⟨j,r,u⟩ := b
    have t : F.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),u⟩⟩
    have m := Finset.mem_filter.mp (F.max'_mem t)
    refine Or.inr ⟨F.max' t,Nat.le_of_lt_succ (Finset.mem_range.mp m.1),m.2,fun a d => ?_⟩
    by_cases e : k < a
    · exact l a e
    exact by_contra fun r => d.not_le (Finset.le_max' F a
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),r⟩))
  push_neg at b
  exact Or.inl (funext fun j => (le_or_lt j k).elim (b j) (l j))

theorem all_sections (s : Dressed) (n : ℕ) :
    powerFibre rowStep (rowInit s) (2^n) ⊆
      {y | y.val n = sequenceOf (y.val 0) n} := by
  apply closure_minimal _
    (isClosed_eq ((continuous_apply n).comp continuous_subtype_val)
      ((continuous_apply n).comp (seq_cont.comp
        ((continuous_apply 0).comp continuous_subtype_val))))
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  obtain ⟨F,_,h⟩ := chunk_word n t
  simp only [mem_setOf_eq,comp_apply,row_advance,h n (Nat.lt_two_pow n),
    h 0 (pow_pos (by decide : 0 < 2) _),seq_zero]

theorem tail_after (d : lastDiff k 0 g) (l : 0 < t) :
    insignia (rowStep^[t] (spine 0)) = insignia (rowStep^[t] (spine g)) ∧
    showBadge (rowStep^[t] (spine 0)) = showBadge (rowStep^[t] (spine g)) ∧
    lastDiff k (tailAt (rowStep^[t] (spine 0))) (tailAt (rowStep^[t] (spine g))) := by
  obtain ⟨F,a,_,f,_,h⟩ := tiles_positive t l (Nat.lt_two_pow t)
  have e : (F (fibreLabel 0)).2.1 = (F (fibreLabel g)).2.1 :=
    sub_eq_zero.mp ((f.colour (fibreLabel 0) (fibreLabel g) rfl).trans (sub_eq_zero.mpr rfl))
  simp only [insignia,showBadge,tailAt,spine,row_advance,Nat.add_zero,sequenceOf,h,
    printBadge,bare,e,eq_self_iff_true,true_and]
  exact ⟨f.same _ _ rfl,f.last _ _ _ d⟩
end
end Lens

#print axioms Lens.spine_cont
#print axioms Lens.tailAt_cont
#print axioms Lens.last_or_same
#print axioms Lens.all_sections
#print axioms Lens.tail_after
