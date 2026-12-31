import StarAtZero
/-! All the idempotents of one minimal right ideal pass the smaller lamp. Its diary still fails the return criterion. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {s : Dressed} {t : ℕ}

theorem badge_matched (u : s.1.1 = true) (l : s.1.2.1 ∈ starSet) :
    ∃ i, ∀ t : ℕ, 0 < t → showBadge (rowStep^[t] (rowInit s)) =
      showBadge (rowStep^[t] (studs i)) := by
  rcases l with a|⟨i,a⟩
  · refine ⟨0,fun t z => ?_⟩
    obtain ⟨F,d,p,f,_,h⟩ := tiles_positive t z (Nat.lt_two_pow t)
    have e := f.colour (pin 0) s.1 u.symm
    change (F (pin 0)).2.1 - (F s.1).2.1 = dot 0 - s.1.2.1 at e
    rw [show s.1.2.1 = 0 from a,sub_zero] at e
    simp only [showBadge,studs,row_advance,Nat.add_zero,sequenceOf,h,printBadge,bare,
      sub_eq_iff_eq_add.mp e,badge,badgeCode_add,badgeCode_quiet p,zero_add]
  · refine ⟨i,fun t z => ?_⟩
    obtain ⟨F,d,_,f,_,h⟩ := tiles_positive t z (Nat.lt_two_pow t)
    have b : (F (pin i)).2.1 = (F s.1).2.1 :=
      sub_eq_zero.mp ((f.colour (pin i) s.1 u.symm).trans (sub_eq_zero.mpr a))
    simp only [showBadge,studs,row_advance,Nat.add_zero,sequenceOf,h,printBadge,bare,b]

theorem fixed_success (e : p+p=p) (b : ∀ i, travel rowStep p (studs i) = studs i) :
    travel rowStep p baseRow ∈ smallerLamp := by
  obtain ⟨s,h⟩ := travel_section e
  obtain ⟨u,l⟩ := fixed_star (b 0)
  rw [← h] at u l ⊢
  obtain ⟨i,w⟩ := badge_matched (s:=s) u l
  have c : IsClosed {f : RowState → RowState |
      showBadge (f (rowInit s)) = showBadge (f (studs i))} :=
    isClosed_eq (showBadge_cont.comp (continuous_apply _))
      (showBadge_cont.comp (continuous_apply _))
  have v : showBadge (travel rowStep p (rowInit s)) =
      showBadge (travel rowStep p (studs i)) :=
    c.mem_of_tendsto (travel_limit rowStep p) (eventually_of_forall fun n => w _ n.property)
  have r : travel rowStep p (rowInit s) = rowInit s := by
    rw [h]
    exact congrFun (travel_idem rowStep_cont e) _
  rw [r,b] at v
  exact ⟨u,fun a => a (congrFun v 0)⟩

theorem fixes_all (a : Inside.minimalLeft L) :
    ∃ p ∈ L, p+p=p ∧ ∀ i, travel rowStep p (studs i) = studs i := by
  have h : inspections rowStep baseRow rowSet rowSet :=
    finite_parties rowStep_cont fun _ b => exact_land rowStep_cont row_carries b
  obtain ⟨p,b,e,f⟩ := each_landing rowStep_cont row_carries.1 Subset.rfl h a
  exact ⟨p,b,e,fix_pins Subset.rfl row_carries (travel_in _ _) f.2
    (travel_idem rowStep_cont e)⟩

theorem strong_diary : Inside.Strong (positiveDates (Diary rowStep baseRow smallerLamp)) := by
  intro L a
  obtain ⟨p,b,e,f⟩ := fixes_all a
  exact ⟨p,b,e,(travel_days small_lamp_clopen).mpr (fixed_success e f)⟩

theorem one_right : Inside.RightSide.hyper (positiveDates (Diary rowStep baseRow smallerLamp)) := by
  have l : Inside.leftIdeal univ := ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩
  obtain ⟨L,_,a⟩ := Inside.choose_minimal l
  obtain ⟨p,h,e,b⟩ := fixes_all a
  refine ⟨_,Inside.RightSide.from_left a h e,fun q r u =>
    (travel_days small_lamp_clopen).mpr (fixed_success u ?_)⟩
  intro i
  have w := same_right a h e r u
  calc
    travel rowStep q (studs i) = travel rowStep q (travel rowStep p (studs i)) :=
      congrArg _ (b i).symm
    _ = travel rowStep (q+p) (studs i) := congrFun (travel_add rowStep_cont q p).symm _
    _ = studs i := by rw [w,b]
end
end Lens

#print axioms Lens.badge_matched
#print axioms Lens.fixed_success
#print axioms Lens.fixes_all
#print axioms Lens.strong_diary
#print axioms Lens.one_right
