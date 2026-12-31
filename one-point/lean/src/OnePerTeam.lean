import OneMissing
/-! Every date selects precisely one member of each irredundant full team. No person is selected on two distinct dates. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}
variable {K : Set Tape}

theorem section_loss (b : Word) (B : Bank) (s : Word) (z : Hue) (t : ℕ) :
    ∃! g : Hue, nextBit^[t] (litTape B s z g) ∈ singleLoss b := by
  let y := nextBit^[t] (litTape B s z z)
  have w (g : Hue) : wanted b (nextBit^[t] (litTape B s z g)) = wanted b y := by
    have a : watchValue b (nextBit^[t] (litTape B s z g)) = watchValue b y := by
      funext n i
      dsimp only [watchValue,y]
      rw [aligned_wait (lit_aligned B s z g) (lit_aligned B s z z)]
    rw [wanted,wanted,a]
  let u := wanted b y - shiftedView y + z
  have l : nextBit^[t] (litTape B s z u) ∈ singleLoss b := by
    change shiftedView _ = wanted _ _
    rw [w,view_translates B s z u t]
    change shiftedView y + (wanted b y - shiftedView y + z - z) = wanted b y
    rw [add_sub_cancel_right,add_comm,sub_add_cancel]
  refine ⟨u,l,fun g q => ?_⟩
  have e : shiftedView (nextBit^[t] (litTape B s z g)) =
      shiftedView (nextBit^[t] (litTape B s z u)) :=
    Eq.trans q ((w g).trans ((w u).symm.trans (Eq.symm l)))
  rw [view_translates B s z g t,view_translates B s z u t] at e
  exact sub_left_inj.mp (add_left_cancel e)

theorem one_per_team (b : Word) (h : K ⊆ torch)
    (e : irredundant nextBit (beginTape blockedBank) K) (t : ℕ) :
    ∃! y, y ∈ K ∧ nextBit^[t] y ∈ singleLoss b := by
  obtain ⟨B,s,z,i,v,r⟩ := all_minimal.mp ⟨h,e⟩
  rw [r,minimalPlan,other_bank (no_success v),image_univ]
  obtain ⟨g,u,l⟩ := section_loss b B s z t
  refine ⟨_,⟨mem_range_self g,u⟩,?_⟩
  rintro y ⟨⟨q,rfl⟩,w⟩
  exact congrArg _ (l q w)

theorem no_repeat_loss (b : Word) (x : Tape) (u : nextBit^[i] x ∈ singleLoss b)
    (v : nextBit^[j] x ∈ singleLoss b) : i = j :=
  one_watch b x (loss_watch b u) (loss_watch b v)

theorem loses_always (b : Word) (h : K ⊆ torch)
    (e : Chorus.carries nextBit (beginTape blockedBank) K) (t : ℕ) :
    ¬ MapsTo nextBit^[t] K (torch \ singleLoss b) := by
  obtain ⟨J,d,v⟩ := pare e
  obtain ⟨y,⟨l,q⟩,_⟩ := one_per_team b (d.trans h) v t
  exact fun m => (m (d l)).2 q
end
end Lens

#print axioms Lens.section_loss
#print axioms Lens.one_per_team
#print axioms Lens.no_repeat_loss
#print axioms Lens.loses_always
