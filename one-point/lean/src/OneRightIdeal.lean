import AlgebraicReturns
import ReadBadges
/-! The right-ideal counterexample and the converse-colour obstruction for uniformly recurrent words. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
universe u
variable {A : Dates}

theorem returns_hyper (a : A ∈ central) : Inside.RightSide.hyper (positiveDates A) := by
  obtain ⟨Y,i,j,r,F,d,m,y,V,o,v,g⟩ := a
  obtain ⟨M,_,b⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,h,e,f⟩ := fixed_in_each d m y b
  refine ⟨_,Inside.RightSide.from_left b h e,fun q z u => ?_⟩
  have t : travel F q y = y := calc
    travel F q y = travel F q (travel F p y) := congrArg _ f.symm
    _ = travel F (q+p) y := congrFun (travel_add d q p).symm _
    _ = y := by rw [same_right b h e z u,f]
  exact Filter.mem_of_superset (hit_open o (t.symm ▸ v : travel F q y ∈ V))
    (fun w l => g _ w.property l.2)

theorem colour_zero : (days pinWord)ᶜ ∈ central := by
  letI : MetrizableSpace RowState := row_meter
  rw [pin_days]
  exact ⟨RowState,inferInstance,inferInstance,inferInstance,rowStep,rowStep_cont,
    row_minimal,baseRow,smallerLampᶜ,small_lamp_clopen.1.isOpen_compl,
    fun w => row_dark w.1,fun _ _ v h => v h.2⟩

theorem both_colours : Inside.RightSide.hyper (positiveDates (days pinWord)) ∧
    Inside.RightSide.hyper (positiveDates (days pinWord))ᶜ := by
  rw [pin_days]
  exact ⟨one_right,returns_hyper (pin_days ▸ colour_zero : (Diary rowStep baseRow smallerLamp)ᶜ ∈ central)⟩

theorem recurrent_right :
    ∃ w : Word, Uniform w ∧ w 0 = false ∧ Inside.RightSide.hyper (positiveDates (days w)) ∧
      (days w)ᶜ ∈ central ∧ days w ∉ central ∧
      ¬Inside.RightSide.veryStrong.{u} (positiveDates (days w)) ∧
      ¬Inside.RightSide.via_f (positiveDates (days w)) := by
  have z : days pinWord ∉ central := pin_days.symm ▸ fails_diary
  exact ⟨pinWord,pin_recur,pin_start,both_colours.1,colour_zero,z,
    fun v => z (closure_to_returns v),fun v => z ((algebraic_equiv _).mp v)⟩
end
end Lens

#print axioms Lens.returns_hyper
#print axioms Lens.colour_zero
#print axioms Lens.both_colours
#print axioms Lens.recurrent_right
