import OnePerTeam
import SparePeople
/-! Even deleting one mark on each date, with each person affected at most once, can block every date of every team in the closure. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}

theorem one_match (b : Word) :
    let x := beginTape blockedBank
    let U := torch \ singleLoss b
    IsOpen U ∧ closure U = torch ∧
    (∀ y ∈ board, Diary nextBit y U = tapeCalendar) ∧ Diary nextBit x U ∈ central ∧
    (∀ y, {t : ℕ | nextBit^[t] y ∈ torch ∧ nextBit^[t] y ∉ U}.Subsingleton) ∧
    Chorus.found nextBit x (closure U) ∧ ¬ compactEntry nextBit x U ∧
    (∀ K ⊆ closure U, Chorus.carries nextBit x K → ∀ t : ℕ, ¬ MapsTo nextBit^[t] K U) ∧
    (∀ K ⊆ closure U, irredundant nextBit x K → ∀ t : ℕ, MapsTo nextBit^[t] K torch →
      ∃! y, y ∈ K ∧ nextBit^[t] y ∉ U) := by
  let x := beginTape blockedBank
  let U := torch \ singleLoss b
  have l : IsOpen U := torch_clopen.2.inter (loss_closed b).isOpen_compl
  have w : closure U = torch := by
    refine Subset.antisymm (closure_minimal (diff_subset _ _) torch_clopen.1) ?_
    intro a j
    apply mem_closure_iff.mpr
    intro V v s
    obtain ⟨t,h,f,g⟩ := tape_minimal x _ (v.inter torch_clopen.2) ⟨a,s,j⟩
    exact ⟨_,f,g,fun e => board_skips b (mem_range_self blockedBank) h (loss_watch b e)⟩
  have q : ∀ y ∈ board, Diary nextBit y U = tapeCalendar := by
    intro y a
    rw [← (on_board a).2]
    ext t
    exact ⟨fun j => ⟨j.1,j.2.1⟩,fun k => ⟨k.1,k.2,fun v =>
      board_skips b a k.1 (loss_watch b v)⟩⟩
  have d : Diary nextBit x U ∈ central := by rw [q x (mem_range_self _)];exact torch_day
  refine ⟨l,w,q,d,?_,closure_required continuous_next d,?_,?_,?_⟩
  · intro y i h j g
    exact no_repeat_loss b y (i:=i) (j:=j) (by_contra fun a => h.2 ⟨h.1,a⟩)
      (by_contra fun a => g.2 ⟨g.1,a⟩)
  · rintro ⟨K,f,h,a⟩
    obtain ⟨t,p⟩ := a univ isOpen_univ (subset_univ _)
    exact loses_always b (f.trans w.subset) h t fun _ j => (p j).2
  · exact fun _ f h => loses_always b (f.trans w.subset) h
  intro K f h t p
  obtain ⟨y,⟨a,i⟩,j⟩ := one_per_team b (f.trans w.subset) h t
  exact ⟨y,⟨a,fun v => v.2 i⟩,fun z k => j z ⟨k.1,by_contra fun e => k.2 ⟨p k.1,e⟩⟩⟩
end
end Lens

#print axioms Lens.one_match
