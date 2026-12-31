import ForcedDistal
import FiniteInspections
/-! After deleting the isolated point, every finite party still returns near the remaining closed plan. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}
variable {p : RowState → RowState}

theorem after_blank (w : s ∈ dressedRow) (e : s.1.2.1 = 0) (z : 0 < t) :
    showBadge (rowStep^[t] (rowInit s)) =
      showBadge (rowStep^[t] (rowInit (bare (pin 0)))) := by
  obtain ⟨F,d,l,f,_,h⟩ := tiles_positive t z (Nat.lt_two_pow t)
  have b := f.colour (pin 0) s.1 (row_lit w.1).symm
  change (F (pin 0)).2.1 - (F s.1).2.1 = dot 0 - s.1.2.1 at b
  rw [e,sub_zero] at b
  have a : (F (pin 0)).2.1 = dot 0 + (F s.1).2.1 := sub_eq_iff_eq_add.mp b
  simp only [showBadge,row_advance,Nat.add_zero,sequenceOf,h,printBadge,bare,a,
    badge,badgeCode_add,badgeCode_quiet l,zero_add]

theorem after_limit (w : s ∈ dressedRow) (e : s.1.2.1 = 0)
    (g : p ∈ envelope rowStep) (b : p ≠ id) :
    showBadge (p (rowInit s)) = showBadge (p (rowInit (bare (pin 0)))) := by
  have a : envelope rowStep ⊆ {id} ∪ {f |
      showBadge (f (rowInit s)) = showBadge (f (rowInit (bare (pin 0))))} := by
    apply closure_minimal _ (isClosed_singleton.union (isClosed_eq
      (showBadge_cont.comp (continuous_apply (rowInit s)))
      (showBadge_cont.comp (continuous_apply (rowInit (bare (pin 0)))))))
    rintro _ ⟨t,rfl⟩
    cases t with
    | zero => exact Or.inl rfl
    | succ t => exact Or.inr (after_blank w e (Nat.succ_pos _))
  exact (a g).resolve_left b

theorem fix_pins (u : K ⊆ rowSet) (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K)
    (g : p ∈ envelope rowStep) (a : MapsTo p K K) (e : p ∘ p = p) (i : ℕ) :
    p (rowInit (bare (pin i))) = rowInit (bare (pin i)) := by
  obtain ⟨s,w,b⟩ := u (a (every_pin u c i))
  have h : meetAt rowStep (rowInit s) (rowInit (bare (pin i))) :=
    ⟨p,g,(congrArg p b).trans (congrFun e _)⟩
  have l : s.1 = pin i := row_unique w.1 (row_distinct (v:=bare (pin i)) (row_lit w.1) h)
  have q : s.2 = blankBadge := w.2.resolve_right (fun r => pin_colour i
    (congrArg (fun p : RowLabel => p.2.1) (l.symm.trans r)))
  exact b.symm.trans (congrArg rowInit (Prod.ext l q))

theorem avoid_badge (u : K ⊆ rowSet) (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K)
    (g : p ∈ envelope rowStep) (a : p ∈ land (rowInit (bare seedLabel)) K K)
    (e : p ∘ p = p) :
    p ∈ land (rowInit (bare seedLabel)) K (K ∩ lightCutᶜ) := by
  have b : p ≠ id := by
    rintro rfl
    exact row_dark (row_bright (u a.1))
  refine ⟨⟨a.1,fun r => ?_⟩,fun y h => ⟨a.2 h,?_⟩⟩
  · have v : p (rowInit (bare seedLabel)) = solitary := by
      change p (rowInit (bare seedLabel)) ∈ ({solitary} : Set RowState)
      rw [← forced_single u c]
      exact ⟨a.1,r⟩
    exact separated_badges litBadge
      ⟨p,g,((congrFun e (rowInit (bare seedLabel))).symm.trans (congrArg p v))⟩
  · have l := fix_pins u c g a.2 e
    obtain ⟨s,w,rfl⟩ := u h
    have m : showBadge (p (rowInit s)) 0 = 0 := by
      by_cases z : s.1.2.1 = 0
      · rw [after_limit w z g b,l]
        rfl
      · have r : ∃ i, s.1 = pin i := by
          rcases w.1 with ⟨x,j⟩|v
          · exact (z (congrArg (fun x : RowLabel => x.2.1) j.symm)).elim
          · obtain ⟨i,b⟩ := v
            exact ⟨i,b.symm⟩
        obtain ⟨i,t⟩ := r
        have d : s.2 = blankBadge := w.2.resolve_right
          (fun v => z (congrArg (fun x : RowLabel => x.2.1) v))
        rw [show s = bare (pin i) from Prod.ext t d,l]
        rfl
    exact fun q => q m

theorem finite_still (u : K ⊆ rowSet) (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K) :
    inspections rowStep (rowInit (bare seedLabel)) K (K ∩ lightCutᶜ) := by
  apply finite_parties rowStep_cont
  intro p s
  obtain ⟨q,b,a,e⟩ := landing_idem rowStep_cont c s
  exact ⟨q,b,avoid_badge u c (composed rowStep_cont b s) a e⟩
end
end Lens

#print axioms Lens.after_blank
#print axioms Lens.after_limit
#print axioms Lens.fix_pins
#print axioms Lens.avoid_badge
#print axioms Lens.finite_still
