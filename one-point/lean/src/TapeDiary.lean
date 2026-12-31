import TapeSchedule
import MainRule
/-! On the binary subshift there is one positive lamp diary and one fixed section of all colours that carries every distinguished dark start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}
variable {K : Set Tape} {D : Shade} {O : Set Tape}

def tapeCalendar := Diary nextBit (beginTape allGraph) torch
def board := range beginTape
def strip := darkFibre nextBit torch tapeCalendar

theorem tape_dates (A : Bank) (t : ℕ) :
    t ∈ Diary nextBit (beginTape A) torch ↔ ∃ r ∈ calendar, t = 5*r := by
  constructor
  · rintro ⟨p',b⟩
    obtain ⟨r,rfl⟩ := no_extra (α:=reel (dark A)) (x:=beginTape A) rfl b
    have q : 0 < r := by omega
    exact ⟨r,⟨q,(marked _ _).mpr ((same_lamp A allGraph q).mp ((lit_from A r).mp b))⟩,rfl⟩
  · rintro ⟨r,⟨j,b⟩,rfl⟩
    exact ⟨by omega,(lit_from _ _).mpr ((same_lamp A allGraph j).mpr ((marked _ _).mp b))⟩

theorem on_board : board ⊆ strip := by
  rintro _ ⟨A,rfl⟩
  exact ⟨light_off A,Set.ext fun _ => (tape_dates A _).trans (tape_dates allGraph _).symm⟩

theorem common_section :
    ∃ g : Hue → Tape, Continuous g ∧ LeftInverse screen g ∧
      range g ⊆ torch ∧ ∀ A, Chorus.carries nextBit (beginTape A) (range g) := by
  have h : HasClique (allGraph 0) :=
    ⟨univ,fun n => ⟨n,mem_univ _,le_rfl⟩,fun _ _ _ _ _ => rfl⟩
  obtain ⟨s,b⟩ := code_exists h
  refine ⟨_,lit_cont allGraph s 0,own_screen _ _ _,range_subset_iff.mpr (light_on _ _ _),
    fun A => ?_⟩
  have e := timed_palette (B:=A) (U:=univ) (Or.inr rfl) b (mem_univ (0:Hue))
    isCompact_univ (fun k => ⟨0,fun l _ => ⟨_,mem_univ _,rfl⟩⟩)
  have d := transmitted e isCompact_univ
  rwa [image_univ] at d

theorem torch_day : tapeCalendar ∈ central := by
  obtain ⟨g,_,_,l,e⟩ := common_section
  exact Chorus.enough continuous_next torch_clopen.2 ⟨_,l,e allGraph⟩

theorem all_lit (x : Tape) (o : IsOpen D) (a : D.Nonempty) :
    Often (fun t => t ∈ Diary nextBit x (torch ∩ screen ⁻¹' D)) := by
  obtain ⟨g,_,h,l,_⟩ := common_section
  obtain ⟨z,w⟩ := a
  exact bounded tape_minimal continuous_next x (torch_clopen.2.inter (o.preimage screen_cont))
    ⟨_,l (mem_range_self z),show screen (g z) ∈ D by rwa [h z]⟩
end
end Lens

#print axioms Lens.tape_dates
#print axioms Lens.on_board
#print axioms Lens.common_section
#print axioms Lens.torch_day
#print axioms Lens.all_lit
