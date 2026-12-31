import ChildDelays
/-! The lamp alone recognises every level of the clock. All points with the same eventual lamp diary as the dark start are at the initial cut. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}

theorem first_clock : decodes nextBit bulb origin (clockSize 0) := by
  intro t h
  obtain ⟨v,g,l⟩ := lit_reference
  obtain ⟨x,b,w⟩ := phase_inverse continuous_next tape_minimal bulb_cont (clock_pos _) h
    (mem_iInter.mp g 0)
  have a : nextBit^[t] x ∈ torch := (same_reading w 0).mpr l
  obtain ⟨_,q,i,d,rfl⟩ := mem_closure_iff.mp b _ (torch_clopen.2.preimage
    (continuous_next.iterate t)) a
  change nextBit^[t] (nextBit^[i] origin) ∈ torch at q
  rw [← iterate_add_apply] at q
  have m : 5 ∣ t+i := no_extra (α:=reel (dark allGraph)) (x:=beginTape allGraph) rfl q
  have e : clockSize 0 = 5 := rfl
  rw [e] at d ⊢
  exact (Nat.dvd_add_left d).mp m

theorem proper_delay {r D : ℕ} (p : 0 < r) (l : r ∣ D+1) (m : r ≠ D+1)
    (b : 8 ≤ D) : ∃ j : ℕ, r ∣ j ∧ 0 < j ∧ j ≠ 2 ∧ j+3 ≤ D := by
  by_cases v : r = 2
  · rw [v]
    exact ⟨4,by decide,by decide,by decide,by omega⟩
  have e := Nat.le_of_dvd (Nat.succ_pos D) l
  have q : r ∣ D+1-r := Nat.dvd_sub e l (dvd_refl _)
  have := Nat.le_of_dvd (by omega : 0 < D+1-r) q
  exact ⟨r,dvd_refl _,p,v,by omega⟩

theorem exact_clock (k : ℕ) : decodes nextBit bulb origin (clockSize k) := by
  induction k with
  | zero => exact first_clock
  | succ k ih =>
    obtain ⟨r,l,m,q⟩ := phase_delay continuous_next tape_minimal bulb_cont (clock_pos (k+1)) origin
    have b := ih r (returns_coarser ((q r).mpr (dvd_refl _)) (clock_chain (Nat.le_succ k)))
    obtain ⟨j,rfl⟩ := b
    rw [clock_step] at m
    have h : j ∣ last k+1 := Nat.dvd_of_mul_dvd_mul_left (clock_pos _) m
    have z : j = last k+1 := by
      by_contra w
      obtain ⟨i,g,p,e,v⟩ := proper_delay (Nat.pos_of_mul_pos_left l) h w (long_list _)
      exact cannot_shift p e v ((q _).mpr (mul_dvd_mul_left _ g))
    intro t a
    rw [clock_step,←z]
    exact (q _).mp a

theorem exact_cut (k : ℕ) : IsClopen (cut k) :=
  phase_clopen continuous_next tape_minimal bulb_cont (clock_pos _) (exact_clock _)

theorem lamp_tail (e : y ∈ alignedStarts)
    (h : ∀ t ≥ n, nextBit^[t] y ∈ torch ↔ nextBit^[t] z ∈ torch) : z ∈ alignedStarts := by
  apply mem_iInter.mpr
  intro k
  exact phase_tail continuous_next tape_minimal bulb_cont (clock_pos _) (exact_clock _)
    (mem_iInter.mp e k) (n:=n) fun i s => Bool.eq_iff_iff.mpr
      ((bulb_on _).trans ((h i s).trans (bulb_on _).symm))

theorem diary_aligned (h : Diary nextBit x torch = tapeCalendar) : x ∈ alignedStarts := by
  refine lamp_tail (y:=origin) (n:=1) (board_aligned ⟨allGraph,rfl⟩) ?_
  intro t g
  have b : t ∈ Diary nextBit x torch ↔ t ∈ tapeCalendar := by rw [h]
  exact ⟨fun a => (b.mpr ⟨g,a⟩).2,fun a => (b.mp ⟨g,a⟩).2⟩

theorem strip_aligned : strip ⊆ alignedStarts := fun _ b => diary_aligned b.2

end
end Lens

#print axioms Lens.first_clock
#print axioms Lens.proper_delay
#print axioms Lens.exact_clock
#print axioms Lens.exact_cut
#print axioms Lens.lamp_tail
#print axioms Lens.diary_aligned
#print axioms Lens.strip_aligned
