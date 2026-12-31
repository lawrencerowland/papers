import Irredundant
import ExactClock
import AllTargets
/-! Every carrier for a point on the common cut has a carrying part on that cut. No irredundant carrier can leave it. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}

def transverse {X : Type} (T : X → X) (K : Set X) :=
  ∀ ⦃x : X⦄, x ∈ K → ∀ t : ℕ, 0 < t → T^[t] x ∉ K

theorem cut_transverse : transverse nextBit alignedStarts := by
  intro x b t h u
  have d := phase_test continuous_next tape_minimal bulb_cont (clock_pos t) (exact_clock t)
    (mem_iInter.mp b t) rfl (mem_iInter.mp u t)
  have := Nat.le_of_dvd h d
  rw [clockSize] at this
  have := grows t
  omega

theorem one_date (x : Tape) : {t : ℕ | nextBit^[t] x ∈ alignedStarts}.Subsingleton := by
  have w (i j : ℕ) (g : nextBit^[i] x ∈ alignedStarts) (b : nextBit^[j] x ∈ alignedStarts) :
      j ≤ i := by
    by_contra! h
    apply cut_transverse g (j-i) (Nat.sub_pos_of_lt h)
    rw [←iterate_add_apply,Nat.sub_add_cancel h.le]
    exact b
  exact fun {i} g {j} b => le_antisymm (w j i b g) (w i j g b)

theorem trim_cut (b : x ∈ alignedStarts) (q : Chorus.carries nextBit x K) :
    Chorus.carries nextBit x (K ∩ alignedStarts) := by
  have w : Directed (· ⊇ ·) (fun k => K ∩ cut k) := by
    intro k l
    exact ⟨max k l,inter_subset_inter Subset.rfl (cut_down (le_max_left _ _)),
      inter_subset_inter Subset.rfl (cut_down (le_max_right _ _))⟩
  have z (k : ℕ) : Chorus.carries nextBit x (K ∩ cut k) :=
    prune continuous_next q (cut_closed _) (mem_iInter.mp b k) (clock_pos k)
      (fun _ d => power_shift continuous_next d)
  have e : K ∩ alignedStarts = ⋂ k, K ∩ cut k := by
    ext y
    exact ⟨fun a => mem_iInter.mpr fun i => ⟨a.1,mem_iInter.mp a.2 i⟩,
      fun a => ⟨(mem_iInter.mp a 0).1,mem_iInter.mpr fun i => (mem_iInter.mp a i).2⟩⟩
  rw [e]
  exact directed_carries w z

theorem indispensable_cut (b : x ∈ alignedStarts) (q : irredundant nextBit x K) :
    K ⊆ alignedStarts :=
  fun _ h => ((q.2 _ (inter_subset_left _ _) (trim_cut b q.1)).symm.subset h).2

theorem trim_found (b : x ∈ alignedStarts) (u : U ∩ alignedStarts ⊆ V)
    (h : Chorus.found nextBit x U) : Chorus.found nextBit x V := by
  obtain ⟨J,l,q⟩ := h
  exact ⟨_,Subset.trans (inter_subset_inter l Subset.rfl) u,trim_cut b q⟩

theorem trim_finite (b : x ∈ alignedStarts) (u : U ∩ alignedStarts ⊆ V)
    (h : finiteTest nextBit x U n) : finiteTest nextBit x V n := by
  obtain ⟨f,l,q⟩ := h
  have g := trim_cut b q
  obtain ⟨f',p⟩ := shrink_tuple (x:=f) g.2.1 (inter_subset_left _ _)
  refine ⟨f',?_,?_⟩ <;> rw [p]
  · exact Subset.trans (inter_subset_inter l Subset.rfl) u
  · exact g

theorem cut_agreement (b : x ∈ alignedStarts) (h : ∀ y ∈ alignedStarts, y ∈ U ↔ y ∈ V) :
    (Chorus.found nextBit x U ↔ Chorus.found nextBit x V) ∧
    (∀ n, finiteTest nextBit x U n ↔ finiteTest nextBit x V n) ∧
    (∀ K, irredundant nextBit x K → (K ⊆ U ↔ K ⊆ V)) := by
  have l : U ∩ alignedStarts ⊆ V := fun _ a => (h _ a.2).mp a.1
  have r : V ∩ alignedStarts ⊆ U := fun _ a => (h _ a.2).mpr a.1
  refine ⟨⟨trim_found b l,trim_found b r⟩,fun _ => ⟨trim_finite b l,trim_finite b r⟩,fun J q => ?_⟩
  exact ⟨fun g _ a => (h _ (indispensable_cut b q a)).mp (g a),
    fun g _ a => (h _ (indispensable_cut b q a)).mpr (g a)⟩

end
end Lens

#print axioms Lens.cut_transverse
#print axioms Lens.one_date
#print axioms Lens.trim_cut
#print axioms Lens.indispensable_cut
#print axioms Lens.trim_found
#print axioms Lens.trim_finite
#print axioms Lens.cut_agreement
