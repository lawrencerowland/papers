import SharpInspections
/-! Every irredundant plan starts on the original section of the shift. Even changing all the marks cannot avoid the extra light. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}
variable {U V : Set RowState} {r l a₀ : ℕ}

def smallerLamp := rowLamp ∩ lightCutᶜ

theorem small_lamp_clopen : IsClopen smallerLamp :=
  row_lamp_open.inter light_clopen.compl

theorem multiple_row (n : ℕ) :
    powerFibre rowStep baseRow (2^n) ⊆
      {y | y.val n = sequenceOf (y.val 0) n} := by
  apply closure_minimal _
    (isClosed_eq ((continuous_apply n).comp continuous_subtype_val)
      ((continuous_apply n).comp (seq_cont.comp
        ((continuous_apply 0).comp continuous_subtype_val))))
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  obtain ⟨F,_,h⟩ := chunk_word n t
  simp only [mem_setOf_eq,comp_apply,baseRow,row_advance,h n (Nat.lt_two_pow n),
    h 0 (pow_pos (by decide : 0 < 2) _),seq_zero]

theorem all_on_row (v : irredundant rowStep baseRow K) : K ⊆ range rowInit := by
  intro y b
  refine ⟨y.val 0,Subtype.ext (funext fun i => ?_)⟩
  have c := prune rowStep_cont v.1 (power_closed rowStep baseRow (2^i))
    (power_start _ _ _) (pow_pos (by decide : 0 < 2) _) (fun _ h => power_shift rowStep_cont h)
  exact (multiple_row i ((v.2 _ (inter_subset_left _ _) c).symm.subset b).2).symm

theorem colour_required (r : K ⊆ rowLamp) (v : irredundant rowStep baseRow K) (i : ℕ) :
    ∃ s : Dressed, rowInit s ∈ K ∧ s.1.1 = true ∧ s.1.2.1 = dot i := by
  obtain ⟨y,b,p,g,_,l,h⟩ := meet_fixed rowStep_cont v.1 (pin_meets i)
  obtain ⟨s,rfl⟩ := all_on_row v b
  exact ⟨s,b,r b,row_distinct (s:=s) (v:=bare (pin i)) (r b) ⟨p,g,h.trans l.symm⟩⟩

theorem misses_globally (r : K ⊆ rowLamp) (v : irredundant rowStep baseRow K)
    (z : 0 < t) : ¬ MapsTo (rowStep^[t]) K smallerLamp := by
  obtain ⟨i,w⟩ := one_pin_misses z
  obtain ⟨s,l,a,b⟩ := colour_required r v i
  obtain ⟨F,d,_,f,_,h⟩ := tiles_positive t z (Nat.lt_two_pow t)
  have q : (F s.1).2.1 = (F (pin i)).2.1 :=
    sub_eq_zero.mp ((f.colour s.1 (pin i) a).trans (sub_eq_zero.mpr b))
  have e : showBadge (rowStep^[t] (rowInit s)) =
      showBadge (rowStep^[t] (rowInit (bare (pin i)))) := by
    simp only [showBadge,row_advance,Nat.add_zero,sequenceOf,h,printBadge,bare,q]
  intro g
  apply (g l).2
  change showBadge _ 0 ≠ 0
  rw [e]
  exact w

theorem no_other_plan : ¬ Chorus.found rowStep baseRow smallerLamp := by
  rintro ⟨K,d,c⟩
  obtain ⟨J,j,v⟩ := pare c
  obtain ⟨t,_,p,_,s⟩ := (v.1.2.2 _ small_lamp_clopen.2 (j.trans d)).late 0
  exact misses_globally (j.trans (d.trans (inter_subset_left _ _))) v p (fun _ h => s _ h)

theorem fails_diary : Diary rowStep baseRow smallerLamp ∉ central := by
  letI : MetrizableSpace RowState := row_meter
  exact fun h => no_other_plan ((Chorus.target rowStep_cont small_lamp_clopen).mp h)
end
end Lens

#print axioms Lens.small_lamp_clopen
#print axioms Lens.multiple_row
#print axioms Lens.all_on_row
#print axioms Lens.colour_required
#print axioms Lens.misses_globally
#print axioms Lens.no_other_plan
#print axioms Lens.fails_diary
