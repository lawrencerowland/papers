import AtMostOnce
/-! One common set of exceptional starts for all subtargets. A row can avoid preassigned laws and preassigned starting positions simultaneously. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y z : Tape} {U V K : Set Tape} {t n m : ℕ} {b : Word}
variable {X : Type} {D E : Set X} {f : Tape → X}

def exceptionPatch (b : Word) := alignedStarts ∩ sealedPart b
def exceptions (b : Word) := ⋃ t : ℕ, nextBit^[t] ⁻¹' exceptionPatch b

def occasional (b : Word) (f : Tape → X) (D : Set X) :=
  torch ∩ ((exceptionPatch b)ᶜ ∪ f ⁻¹' D)

theorem patch_closed (b : Word) : IsClosed (exceptionPatch b) := aligned_closed.inter (sealed_closed b)

theorem exception_small (b : Word) :
    Dense (exceptions b)ᶜ ∧ IsGδ (exceptions b)ᶜ ∧
      (∀ μ : Measure Tape, IsFiniteMeasure μ → MeasurePreserving nextBit μ μ → μ (exceptions b) = 0) ∧
      (∀ x ∈ strip, x ∉ exceptions b) := by
  have u : exceptions b ⊆ meetsCut := iUnion_mono fun _ _ e => e.1
  refine ⟨cut_ordinary.1.mono (compl_subset_compl.mpr u),?_,
    fun μ h m => measure_mono_null u (invariant_null μ m),fun x v w => ?_⟩
  · rw [exceptions,compl_iUnion]
    exact IsGδ.iInter fun i => ((patch_closed b).preimage
      (continuous_next.iterate i)).isOpen_compl.isGδ
  · obtain ⟨t,p⟩ := mem_iUnion.mp w
    cases t with
    | zero => exact v.1 p.2.1
    | succ t => exact cut_transverse (strip_aligned v) _ (Nat.succ_pos _) p.1

theorem private_row (μ : ℕ → Measure Tape) [∀ i, SFinite (μ i)]
    (E : Set Tape) (d : E.Countable) :
    ∃ b, (∀ i, μ i (exceptions b) = 0) ∧ ∀ x ∈ E, x ∉ exceptions b := by
  have c := countable_iUnion fun i => countable_iUnion fun t => positive_rows (μ i) t
  have s := countable_iUnion fun t : ℕ => d.image (rowID ∘ nextBit^[t])
  obtain ⟨b,h⟩ := beyond_countable (c.union s)
  refine ⟨b,fun i => measure_iUnion_null fun t =>
    measure_mono_null (fun _ e => e.2) (show μ i (nextBit^[t] ⁻¹' sealedPart b) = 0 from ?_),?_⟩
  · exact le_antisymm (le_of_not_gt fun e => h (Or.inl (mem_iUnion₂.mpr ⟨i,t,e⟩))) (zero_le _)
  · intro x a r
    obtain ⟨n,v⟩ := mem_iUnion.mp r
    exact h (Or.inr (mem_iUnion.mpr ⟨n,x,a,v.2.2.2⟩))

theorem occasional_alt (b : Word) (f : Tape → X) (D : Set X) :
    occasional b f D = withLamp (torch ∩ ((sealedPart b)ᶜ ∪ f ⁻¹' D)) := by
  ext x
  simp only [occasional,withLamp,exceptionPatch,mem_inter_iff,mem_union,mem_compl_iff,mem_diff]
  constructor
  · rintro ⟨u,t|v⟩
    · by_cases e : x ∈ alignedStarts
      · exact Or.inl ⟨u,Or.inl fun s => t ⟨e,s⟩⟩
      · exact Or.inr ⟨u,e⟩
    · exact Or.inl ⟨u,Or.inr v⟩
  · rintro (⟨u,t|v⟩|⟨u,e⟩)
    · exact ⟨u,Or.inl fun g => t g.2⟩
    · exact ⟨u,Or.inr v⟩
    · exact ⟨u,Or.inl fun g => e g.1⟩

theorem occasional_open [TopologicalSpace X] (h : Continuous f) (b : Word) (D : Set X) :
    closure (occasional b f D) = torch ∧ (IsOpen D → IsOpen (occasional b f D)) := by
  refine ⟨?_,fun o => torch_clopen.2.inter
    ((patch_closed b).isOpen_compl.union (o.preimage h))⟩
  rw [occasional_alt]
  exact (lamp_topology (inter_subset_left _ _)).1

theorem away_diary (h : x ∉ exceptions b) (f : Tape → X) (D : Set X) :
    Diary nextBit x (occasional b f D) = Diary nextBit x torch := by
  ext i
  refine and_congr_right fun _ => ⟨And.left,fun l => ⟨l,Or.inl ?_⟩⟩
  exact fun r => h (mem_iUnion.mpr ⟨i,r⟩)
end
end Lens

#print axioms Lens.patch_closed
#print axioms Lens.exception_small
#print axioms Lens.private_row
#print axioms Lens.occasional_alt
#print axioms Lens.occasional_open
#print axioms Lens.away_diary
