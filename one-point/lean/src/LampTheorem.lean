import AllPrograms
/-! The universal system, the original diary and the permissible days are fixed before the input space and all its analytic specifications. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

def ruleFor {X : Type} [TopologicalSpace X] (T : X → X) (L : Set X) (c : X → Hue)
    (D : Set X) (H : Shade → Dates) (W : Dates) :=
  Continuous T ∧ Minimal T ∧ IsClopen L ∧ Continuous c ∧
    (∀ x V, IsOpen V → V.Nonempty → Often (fun t => t ∈ Diary T x (L ∩ c ⁻¹' V))) ∧
    W ∈ central ∧ D.Nonempty ∧ IsCompact D ∧ D ⊆ darkFibre T L W ∧
    (∀ x ∈ D, ∀ y ∈ D, ∀ n, (∀ V, IsClopen V → n ∉ H V) → c (T^[n] x) = c (T^[n] y)) ∧
    (∀ (P : Type) [TopologicalSpace P] [PolishSpace P] (j : P → Baire),
      Continuous j → Injective j →
      localised T L c D H P ∧
      ∀ D', D ⊆ D' → D' ⊆ darkFibre T L W → ∀ E : Shade → Set P,
      requests T L c D' E ↔ obeys E ∧ columns E)

theorem realised {H : Shade → Dates} (v : placed H) :
    ruleFor step lamp display insidePanel H calendar := by
  refine ⟨step_cont,minimal,lamp_clopen,display_cont,fun a _ => all_observed a,
    lit_days,range_nonempty _,compact_panel,part,fun _ h _ r _ => same_outside v h r,?_⟩
  intro P _ _ j a b
  exact ⟨all_programs a b v,fun _ => complete a b⟩

theorem one_machine (H : Shade → Dates) (d : roomFor H) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (T : X → X) (L : Set X) (c : X → Hue) (D : Set X) (W : Dates), ruleFor T L c D H W := by
  obtain ⟨t,q⟩ := layout_choice d
  letI : Layout := t
  exact ⟨State,inferInstance,inferInstance,metre,step,lamp,display,insidePanel,calendar,realised q⟩

theorem bit_path : ∃ j : Word → Baire, Continuous j ∧ Injective j := by
  let encode := fun b : Bool => if b then 1 else (0:ℕ)
  have a : Continuous encode := continuous_of_discreteTopology
  refine ⟨fun x n => encode (x n),continuous_pi fun n => a.comp (continuous_apply n),?_⟩
  intro x y h
  funext n
  have d : encode (x n) = encode (y n) := congrFun h n
  cases p : x n <;> cases q : y n <;> simp [p,q,encode] at d ⊢

theorem cantor_settings (E : Shade → Set Word) :
    requests step lamp display entire E ↔ obeys E ∧ columns E := by
  obtain ⟨j,u,v⟩ := bit_path
  exact entire_fibre u v E

theorem baire_settings (E : Shade → Set Baire) :
    requests step lamp display entire E ↔ obeys E ∧ columns E :=
  entire_fibre continuous_id injective_id E

end
end Lens

#print axioms Lens.realised
#print axioms Lens.one_machine
#print axioms Lens.bit_path
#print axioms Lens.cantor_settings
#print axioms Lens.baire_settings
