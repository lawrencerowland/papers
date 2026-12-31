import DemandedBadges
/-! Two clopen cuts single out respectively an isolated distal mark and a Cantor set of such marks. They all have the same successor. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}

def solitary := rowInit (badgeEnd litBadge)
def copies (g : Hue) := rowInit (badgeEnd (manyBadges g))
def lightCut := {x | showBadge x 0 ≠ 0}
def crowdCut := {x | showBadge x 0 = 0 ∧ showBadge x 1 = 1}

theorem light_clopen : IsClopen lightCut :=
  (isClopen_discrete ({0}ᶜ : Set Digit)).preimage
    ((continuous_apply 0).comp showBadge_cont)

theorem crowd_clopen : IsClopen crowdCut :=
  ((isClopen_discrete ({0} : Set Digit)).preimage
    ((continuous_apply 0).comp showBadge_cont)).inter
    ((isClopen_discrete ({1} : Set Digit)).preimage
    ((continuous_apply 1).comp showBadge_cont))

theorem crowded : Continuous copies ∧ Injective copies :=
  ⟨rowInit_cont.comp (end_cont.comp badge_family.1),
    fun _ _ e => badge_family.2.1 (congrArg Prod.snd (rowInit_inj e))⟩

theorem dark_tail (a : Badge) (h : a.val 0 = 0) (w : a.val 1 = 1) :
    a = manyBadges (fun j => a.val (j+2)) := by
  apply Subtype.ext
  funext i
  match i with
  | 0 => exact h
  | 1 => exact w
  | i+2 => simp [manyBadges]

theorem forced_single (u : K ⊆ rowSet)
    (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K) :
    K ∩ lightCut = {solitary} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨every_badge u c _,?_⟩)
  · rintro y ⟨w,h⟩
    obtain ⟨s,g,rfl⟩ := u w
    change s.2.val 0 ≠ 0 at h
    have b : s.2 ≠ blankBadge := fun q => h (congrFun (congrArg Subtype.val q) _)
    exact congrArg rowInit (show s = badgeEnd litBadge from
      Prod.ext (g.2.resolve_left b) ((litBadge_test _).mp h))
  · exact (litBadge_test litBadge).mpr rfl

theorem forced_crowd (u : K ⊆ rowSet)
    (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K) :
    K ∩ crowdCut = range copies := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨w,h⟩
    obtain ⟨s,g,rfl⟩ := u w
    change s.2.val 0 = 0 ∧ s.2.val 1 = 1 at h
    have b : s.2 ≠ blankBadge := by
      intro e
      simp [e,blankBadge] at h
    let p : Hue := fun j => s.2.val (j+2)
    have t : s = badgeEnd (manyBadges p) :=
      Prod.ext (g.2.resolve_left b) (dark_tail s.2 h.1 h.2)
    exact ⟨p,congrArg rowInit t.symm⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨every_badge u c _,rfl,rfl⟩

theorem forget_badges (a b : Badge) :
    rowStep (rowInit (badgeEnd a)) = rowStep (rowInit (badgeEnd b)) := by
  apply Subtype.ext
  funext j
  change sequenceOf (badgeEnd a) (j+1) = sequenceOf (badgeEnd b) (j+1)
  obtain ⟨F,d,_,_,_,h⟩ := tiles_positive (j+1) (Nat.succ_pos j) (Nat.lt_two_pow _)
  rw [sequenceOf,sequenceOf,h,h]
  rfl

theorem separated_badges (a : Badge) :
    ¬ meetAt rowStep (rowInit (bare seedLabel)) (rowInit (badgeEnd a)) :=
  row_distal limit_last
end
end Lens

#print axioms Lens.light_clopen
#print axioms Lens.crowd_clopen
#print axioms Lens.crowded
#print axioms Lens.dark_tail
#print axioms Lens.forced_single
#print axioms Lens.forced_crowd
#print axioms Lens.forget_badges
#print axioms Lens.separated_badges
