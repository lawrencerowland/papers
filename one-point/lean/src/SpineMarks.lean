import TailRecurrence
/-! A compact convergent sequence of marks. Every one stays away from its common start. A single mark can nevertheless work repeatedly for any prescribed common accuracy. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {s : Dressed} {t : ℕ}
variable {g h : Hue} {i j k n : ℕ} {U V : Set RowState}

def delayBit (i : ℕ) := dot 0 + dot (i+1)
def spineMarks := insert (spine (dot 0)) (range (fun i => spine (delayBit i)))

theorem ends_high (i : ℕ) : lastDiff (i+1) 0 (delayBit i) := by
  constructor
  · simp [delayBit,dot]
  intro j b
  simp [delayBit,dot,show j ≠ 0 by omega,b.ne']

theorem on_changes : spineMarks ⊆ finChanges := by
  rintro _ (rfl|⟨i,rfl⟩)
  · exact ⟨_,⟨0,limit_last⟩,rfl⟩
  exact ⟨_,⟨i+1,ends_high i⟩,rfl⟩

theorem apart_spine : ∀ z ∈ spineMarks, ¬ meetAt rowStep (spine 0) z := by
  intro z b
  obtain ⟨g,⟨k,u⟩,rfl⟩ := on_changes b
  exact row_distal (s:=bare (fibreLabel 0)) (v:=bare (fibreLabel g)) u

theorem late_digit : Tendsto (fun i => dot (i+1)) atTop (𝓝 (0 : Hue)) := by
  rw [tendsto_pi_nhds]
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with i u
  simp [dot,show j ≠ i+1 by omega]

theorem marks_compact : IsCompact spineMarks := by
  have t : Tendsto delayBit atTop (𝓝 (dot 0)) := by
    simpa [delayBit] using (tendsto_const_nhds (x:=dot 0)).add late_digit
  exact (spine_cont.continuousAt.tendsto.comp t).isCompact_insert_range

theorem strike_low (i : ℕ) : strikeBits i (delayBit i) = dot (i+1) := by
  funext j
  by_cases h : j = 0
  · subst j
    simp [strikeBits,delayBit,dot,Nat.le_add_left]
  by_cases w : i < j
  · simp [strikeBits,delayBit,dot,h,w,max_eq_right (Nat.succ_le_succ w.le),w.ne']
  simp [strikeBits,delayBit,dot,h,w]

theorem play_on_spine (i : ℕ) (g : Hue) :
    playRow (0,.inl i) (bare (fibreLabel g)) = bare (fibreLabel (strikeBits i g)) := by
  have z : badge 1 0 = blankBadge := badge_is_blank (by simp [badgeCode])
  simp [playRow,execute,bare,printBadge,fibreLabel,strike,z]
end
end Lens

#print axioms Lens.ends_high
#print axioms Lens.on_changes
#print axioms Lens.apart_spine
#print axioms Lens.late_digit
#print axioms Lens.marks_compact
#print axioms Lens.strike_low
#print axioms Lens.play_on_spine
