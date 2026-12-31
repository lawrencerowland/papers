import FiniteTail
/-! Any collection of finite modifications returns together in every finite list, even with the starting point. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {s : Dressed} {t : ℕ}
variable {g h : Hue} {i j k n : ℕ} {U V : Set RowState}

theorem spine_reading {Y : Type} [TopologicalSpace Y] [T2Space Y] {v : RowState → Y}
    (l : Continuous v) (p : Inside.Beta) {g : Hue}
    (a : travel rowStep p (spine 0) = spine 0)
    (b : ∀ t : ℕ, 0 < t → v (rowStep^[t] (spine 0)) = v (rowStep^[t] (spine g))) :
    v (travel rowStep p (spine g)) = v (spine 0) := by
  have u := l.continuousAt.tendsto.comp (travel_at rowStep p (spine 0))
  have w := l.continuousAt.tendsto.comp (travel_at rowStep p (spine g))
  have d := tendsto_nhds_unique w (u.congr' (eventually_of_forall fun t => b _ t.property))
  exact d.trans (congrArg v a)

theorem fixes_changes (e : p+p=p) (a : travel rowStep p (spine 0) = spine 0)
    (b : lastDiff k 0 g) : travel rowStep p (spine g) = spine g := by
  let y := travel rowStep p (spine g)
  have l : rowInit (y.val 0) = y := by
    apply Subtype.ext
    exact funext fun i => (all_sections _ i (travel_power e
      (pow_pos (by decide : 0 < 2) _) rowStep (spine g))).symm
  have t : meetAt rowStep (rowInit (y.val 0)) (spine g) := by
    rw [l]
    exact ⟨_,travel_in _ p,congrFun (travel_idem rowStep_cont e) _⟩
  have u : (y.val 0).1.1 = true :=
    spine_reading (g:=g) insignia_cont p a fun _ v => (tail_after b v).1
  have v : (y.val 0).1.2.1 = 0 := row_distinct (s:=y.val 0) (v:=bare (fibreLabel g)) u t
  have d : (y.val 0).2 = blankBadge := Subtype.ext
    (spine_reading (g:=g) showBadge_cont p a fun _ v => (tail_after b v).2.1)
  have q : ∀ j > k, (y.val 0).1.2.2 j = g j := by
    intro j r
    have f : (y.val 0).1.2.2 j = (0 : Hue) j :=
      spine_reading (g:=g) ((continuous_apply j).comp tailAt_cont) p a
        (fun _ m => (tail_after b m).2.2.2 j r)
    exact f.trans (b.2 j r)
  have f : (y.val 0).1.2.2 = g := by
    rcases last_or_same q with g|⟨i,_,z⟩
    · exact g
    exact (row_distal (s:=y.val 0) (v:=bare (fibreLabel g)) z t).elim
  exact l.symm.trans (congrArg rowInit (show y.val 0 = bare (fibreLabel g)
    from Prod.ext (Prod.ext u (Prod.ext v f)) d))

def finChanges := {z | ∃ g, (∃ k, lastDiff k 0 g) ∧ spine g = z}

theorem together_changes :
    periodicTogether rowStep (insert (spine 0) finChanges) := by
  apply common_fixer.mpr
  intro M v
  obtain ⟨p,b,e,h⟩ := fixed_in_each rowStep_cont row_minimal (spine 0) v
  refine ⟨p,b,?_⟩
  rintro _ (rfl|⟨g,⟨k,l⟩,rfl⟩)
  · exact h
  exact fixes_changes e h l
end
end Lens

#print axioms Lens.spine_reading
#print axioms Lens.fixes_changes
#print axioms Lens.together_changes
