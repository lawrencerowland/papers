import StampBits
/-! A compact readout with a Cantor part and a single isolated value. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {i j m n k d t : ℕ} {g h : Hue}

def badgeSet := {g : Hue | g 0 = 0 ∨ g = dot 0}
abbrev Badge := ↥badgeSet
def blankBadge : Badge := ⟨0,Or.inl rfl⟩
def litBadge : Badge := ⟨dot 0,Or.inr rfl⟩

instance badgeCompact : CompactSpace Badge :=
  isCompact_iff_compactSpace.mp
    ((isClosed_eq (continuous_apply 0) continuous_const).union
      (isClosed_eq continuous_id continuous_const)).isCompact

def face (w : Chips d) : Badge :=
  if h : pad w 0 = 0 then ⟨pad w,Or.inl h⟩ else litBadge

def badge (d : ℕ) (g : Hue) := face (badgeCode d g)

theorem badge_cont (d : ℕ) : Continuous (badge d) :=
  continuous_of_discreteTopology.comp (badgeCode_cont d)

theorem badge_is_blank (e : badgeCode d g = 0) : badge d g = blankBadge := by
  have a : pad (0 : Chips d) = 0 := by
    funext j
    simp only [pad]
    split <;> rfl
  unfold badge face
  rw [e]
  have h : pad (0 : Chips d) 0 = 0 := by rw [a];rfl
  rw [dif_pos h]
  exact Subtype.ext a

theorem face_correct (a : Badge) (u : 0 < d) :
    take d (face (take d a.val)).val = take d a.val := by
  have t : pad (take d a.val) 0 = a.val 0 := by simp [pad,u,take_at]
  rw [face]
  split
  · exact take_pad _
  · next e =>
    have b : a.val = dot 0 := a.property.resolve_left (fun r => e (t.trans r))
    exact congrArg _ b.symm

theorem all_badges (g : Hue) (a : Badge) (u : 0 < d) :
    ∃ i < reach d, d ≤ i ∧ take d (badge d (g + dot i)).val = take d a.val := by
  obtain ⟨i,b,c,h⟩ := badgeCode_all g (take d a.val)
  exact ⟨i,b,c,by rw [badge,h,face_correct _ u]⟩

theorem litBadge_test (a : Badge) : a.val 0 ≠ 0 ↔ a = litBadge :=
  ⟨fun t => Subtype.ext (a.property.resolve_left t), by rintro rfl;simp [litBadge,dot]⟩

def manyBadges (g : Hue) : Badge :=
  ⟨fun i => if i = 0 then 0 else if i = 1 then 1 else g (i-2),Or.inl (by simp)⟩

theorem badge_family : Continuous manyBadges ∧ Injective manyBadges ∧
    ∀ g, manyBadges g ≠ blankBadge ∧ manyBadges g ≠ litBadge := by
  refine ⟨Continuous.subtype_mk ?_ _,?_,fun g => ⟨?_,?_⟩⟩
  · apply continuous_pi
    intro i
    split
    · exact continuous_const
    split
    · exact continuous_const
    exact continuous_apply _
  · intro g h e
    funext i
    have u := congrFun (congrArg Subtype.val e) (i+2)
    simpa [manyBadges] using u
  · intro e
    have u := congrFun (congrArg Subtype.val e) 1
    simp [manyBadges,blankBadge] at u
  · intro e
    have u := congrFun (congrArg Subtype.val e) 0
    simp [manyBadges,litBadge,dot] at u
end
end Lens

#print axioms Lens.badge_cont
#print axioms Lens.badge_is_blank
#print axioms Lens.face_correct
#print axioms Lens.all_badges
#print axioms Lens.litBadge_test
#print axioms Lens.badge_family
