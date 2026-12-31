import Badges
/-! All points on the comparison row have a blankBadge badge, except at the distinguished endpoint where every badge is available. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter


abbrev Dressed := RowLabel × Badge
def bare (y : RowLabel) : Dressed := (y,blankBadge)
def badgeEnd (a : Badge) : Dressed := (limitLabel,a)

def dressedRow : Set Dressed := {s | s.1 ∈ panelRow ∧ (s.2 = blankBadge ∨ s.1 = limitLabel)}

def printBadge (d : ℕ) (y : RowLabel) : Dressed :=
  (y,badge d y.2.1)
def glimpse (n : ℕ) (s : Dressed) := (glance n s.1,take n s.2.val)

variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}
variable {s v w : Dressed} {A B : Dressed → Dressed} {d : ℕ}

theorem bare_cont : Continuous bare := continuous_id.prod_mk continuous_const

theorem end_cont : Continuous badgeEnd := continuous_const.prod_mk continuous_id

theorem printBadge_cont (d : ℕ) : Continuous (printBadge d) :=
  continuous_id.prod_mk ((badge_cont d).comp (continuous_fst.comp continuous_snd))

theorem bare_in (h : y ∈ panelRow) : bare y ∈ dressedRow := ⟨h,Or.inl rfl⟩
theorem end_in (a : Badge) : badgeEnd a ∈ dressedRow :=
  ⟨Or.inl ⟨dot 0,rfl⟩,Or.inr rfl⟩

theorem dressed_compact : IsCompact dressedRow := by
  have c : IsClosed dressedRow :=
    (compact_row.isClosed.preimage continuous_fst).inter
      ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_fst continuous_const))
  exact c.isCompact

theorem glance_lower (d : m ≤ n) (e : glance n y = glance n z) :
    glance m y = glance m z := by
  simp only [glance,Prod.mk.injEq] at e ⊢
  exact ⟨e.1,lower d e.2.1,lower d e.2.2⟩

theorem glance_inj (d : ∀ n, glance n y = glance n z) : y = z := by
  simp only [glance,Prod.mk.injEq] at d
  exact Prod.ext (d 0).1 (Prod.ext
    (funext fun i => (sees _).mp (d (i+1)).2.1 i (Nat.lt_succ_self _))
    (funext fun i => (sees _).mp (d (i+1)).2.2 i (Nat.lt_succ_self _)))

theorem inspect_colour (e : glance n y = glance n z) : take n y.2.1 = take n z.2.1 :=
  congrArg (fun t => t.2.1) e

theorem later_pin (u : n ≤ i) : glance n (pin i) = glance n limitLabel := by
  have a : take n (dot i) = take n 0 :=
    (sees _).mpr fun j h => by simp [dot,(h.trans_le u).ne]
  have b : take n (tailBits i) = take n (dot 0) :=
    (sees _).mpr fun j h => by simp [tailBits,dot,not_lt.mpr (h.trans_le u).le]
  exact Prod.ext rfl (Prod.ext a b)

theorem glimpse_landing (u : z ∈ panelRow) (e : glance (reach (n+1)) y =
    glance (reach (n+1)) z) :
    ∃ v ∈ dressedRow, glimpse n (printBadge (n+1) y) = glimpse n v := by
  have w := glance_lower (show n ≤ reach (n+1) by unfold reach;omega) e
  have c := badgeCode_reads (inspect_colour e)
  by_cases a : badgeCode (n+1) z.2.1 = 0
  · exact ⟨bare z,bare_in u,Prod.ext w (congrArg
      (fun a : Badge => take n a.val) (badge_is_blank (c.trans a)))⟩
  · have b : glance n z = glance n limitLabel := by
      rcases u with ⟨g,rfl⟩|⟨i,rfl⟩
      · exact (a (by simp [badgeCode,fibreLabel])).elim
      · exact later_pin (Nat.le_of_succ_le (le_of_not_gt (fun j => a (badgeCode_quiet j))))
    exact ⟨_,end_in (badge (n+1) y.2.1),Prod.ext (w.trans b) rfl⟩
end
end Lens

#print axioms Lens.bare_cont
#print axioms Lens.end_cont
#print axioms Lens.printBadge_cont
#print axioms Lens.bare_in
#print axioms Lens.end_in
#print axioms Lens.dressed_compact
#print axioms Lens.glance_lower
#print axioms Lens.glance_inj
#print axioms Lens.inspect_colour
#print axioms Lens.later_pin
#print axioms Lens.glimpse_landing
