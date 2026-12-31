import Snap
/-! One instruction can return a whole compact row to any prescribed precision. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}

def repair (n : ℕ) (b : Chips n) (v : Fin n → Chips n) (y : RowLabel) : RowLabel :=
  (true, y.2.1 + pad b, snap v y.2.2)

theorem repair_ok (b : Chips n) (v : Fin n → Chips n) :
    Motion (repair n b v) := by
  refine ⟨continuous_const.prod_mk
    (((continuous_fst.comp continuous_snd).add continuous_const).prod_mk
      ((snap_cont v).comp (continuous_snd.comp continuous_snd))),fun _ _ _ => rfl,
      fun y z _ => ?_,fun _ _ _ d => snap_last v d⟩
  simp [repair]

def fixColour (n : ℕ) (F : RowLabel → RowLabel) :=
  - take n (F (fibreLabel 0)).2.1

def amended (n : ℕ) (F : RowLabel → RowLabel) :=
  repair n (fixColour n F) (chosenPins n F) ∘ F

def glance (n : ℕ) (y : RowLabel) : Bool × Chips n × Chips n :=
  (y.1,take n y.2.1,take n y.2.2)

theorem glance_cont (n : ℕ) : Continuous (glance n) :=
  continuous_fst.prod_mk (((take_cont n).comp (continuous_fst.comp continuous_snd)).prod_mk
    ((take_cont n).comp (continuous_snd.comp continuous_snd)))

theorem fix_work (n : ℕ) (f : Motion F) (e : y.1 = true) :
    take n (amended n F y).2.1 = take n y.2.1 := by
  have a : (F y).2.1 - (F (fibreLabel 0)).2.1 = y.2.1 := by
    rw [f.colour y (fibreLabel 0) e]
    exact sub_zero _
  change take n ((F y).2.1 + pad (fixColour n F)) = _
  rw [map_add,take_pad,fixColour,← sub_eq_add_neg,← map_sub,a]

theorem zero_work (e : (amended n F y).1 = true)
    (a : take n (amended n F y).2.1 = 0) :
    ∃ z ∈ panelRow, glance n (amended n F y) = glance n z := by
  refine ⟨fibreLabel (amended n F y).2.2,Or.inl ⟨_,rfl⟩,?_⟩
  simp only [glance,e,a,fibreLabel,map_zero]

theorem row_work (f : Motion F) (u : y ∈ panelRow) (n : ℕ) :
    ∃ z ∈ panelRow, glance n (amended n F y) = glance n z := by
  have v := fix_work n f (row_lit u)
  rcases u with ⟨g,rfl⟩ | ⟨i,rfl⟩
  · exact zero_work rfl (v.trans (map_zero _))
  · by_cases e : i < n
    · exact ⟨pin i,Or.inr ⟨_,rfl⟩,congrArg (Prod.mk true)
        (Prod.ext v (snap_pins f ⟨i,e⟩))⟩
    · apply zero_work rfl
      rw [v]
      funext j
      have a : j.val ≠ i := by omega
      simp [pin,take_at,dot,a]

theorem amend_all (f : Motion F) (v : sends F ∨ F = id) (n : ℕ)
    (a : y ∈ insert seedLabel panelRow) :
    ∃ z ∈ panelRow, glance n (amended n F y) = glance n z := by
  rcases a with e|u
  · change y = seedLabel at e
    subst y
    rcases v with (⟨_,c⟩|⟨i,c⟩)|rfl
    · apply zero_work rfl
      change take n ((F seedLabel).2.1 + pad (fixColour n F)) = 0
      rw [c,map_add,take_pad,fixColour,← sub_eq_add_neg,sub_self]
    · have b : amended n F seedLabel = amended n F (pin i) :=
        congrArg (repair n (fixColour n F) (chosenPins n F)) c
      rw [b]
      exact row_work f (Or.inr ⟨_,rfl⟩) n
    · apply zero_work rfl
      simp [amended,repair,seedLabel,fixColour,fibreLabel,take_pad]
  · exact row_work f u n
end
end Lens

#print axioms Lens.repair_ok
#print axioms Lens.glance_cont
#print axioms Lens.fix_work
#print axioms Lens.zero_work
#print axioms Lens.row_work
#print axioms Lens.amend_all
