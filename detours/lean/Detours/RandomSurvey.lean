import Detours.Sampling

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits
open scoped ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Fieldwork

open Collection

variable {S Ω : Type} [MeasurableSpace Ω] {M : Machine S} {init : Ω → S}
  {μ : Measure Ω} {p : ℝ≥0∞} {b : Bool} {f : Plane → ℝ} {G : ℕ → Plane → ℝ}

/-- The same set of seeds works for the whole tail. In the absence of
measurability this intermediate bound uses outer measure. -/
theorem same_seeds (h : copies G f) (hp : p < μ (verdict M init f b)) :
    ∃ N : ℕ, p < μ (verdict M init f b ∩ ⋂ j ≥ N, verdict M init (G j) b) := by
  let E := fun N : ℕ => verdict M init f b ∩ ⋂ j ≥ N, verdict M init (G j) b
  have hm : Monotone E := by
    intro i j hij seed hs
    exact ⟨hs.1,mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hs.2 k (hij.trans hk)⟩
  have hs : verdict M init f b ⊆ ⋃ N, E N := by
    rintro seed ⟨n,hn⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 (play h M n (init seed))
    exact mem_iUnion.mpr ⟨N,⟨n,hn⟩,mem_iInter₂.mpr fun k hk => ⟨n,(hN k hk).trans hn⟩⟩
  have hu := hp.trans_le (measure_mono hs)
  rw [hm.measure_iUnion] at hu
  exact lt_iSup_iff.mp hu

/-- A sequence chosen before the instrument or the law of its seed. -/
theorem common_tail (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop) :
    ∃ G : ℕ → Plane → ℝ, (∀ k, alternative B (G k)) ∧
      (∀ (T : Type) (A : Machine T) (n : ℕ) (s : T),
        ∀ᶠ k in atTop, run A (G k) n s = run A (Last.hill 0) n s) ∧
      (∀ (U T : Type) [MeasurableSpace U] (μ : Measure U) (A : Machine T) (start : U → T)
        (b : Bool) (p : ℝ≥0∞), p < μ (verdict A start (Last.hill 0) b) →
          ∃ N : ℕ, p < μ (verdict A start (Last.hill 0) b ∩ ⋂ j ≥ N, verdict A start (G j) b)) := by
  obtain ⟨G,hG,h⟩ := sequence B hB
  exact ⟨G,hG,fun _ => play h,fun _ _ _ _ _ _ _ _ hp => same_seeds h hp⟩

theorem other_side [IsProbabilityMeasure μ]
    (hmeas : MeasurableSet (verdict M init f false))
    (hp : 1/2 < μ (verdict M init f true)) : μ (verdict M init f false) < 1/2 := by
  have ht := measure_union (μ := μ) (exclusive M init f) hmeas
  by_contra! hn
  have hu : 1 < μ (verdict M init f true ∪ verdict M init f false) := by
    rw [ht]
    calc
      (1:ℝ≥0∞) = 1/2 + 1/2 := (ENNReal.add_halves _).symm
      _ < μ (verdict M init f true) + 1/2 := (ENNReal.add_lt_add_iff_right (show (1:ℝ≥0∞)/2 ≠ ⊤ by finiteness)).mpr hp
      _ ≤ _ := add_le_add le_rfl hn
  exact hu.not_ge prob_le_one

/-- On the reference, true is correct. On every other hill offered
in the conclusion even a continuous path fails. Nontermination is
never counted as a correct answer. -/
theorem half [IsProbabilityMeasure μ] (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop)
    (hmeas : ∀ g, alternative B g → MeasurableSet (verdict M init g false)) :
    crosses (Last.hill 0) 400 265 ∧
    (μ (verdict M init (Last.hill 0) true) ≤ 1/2 ∨
      ∃ g, alternative B g ∧ μ (verdict M init g false) < 1/2) := by
  refine ⟨short_reference,?_⟩
  rcases le_or_gt (μ (verdict M init (Last.hill 0) true)) (1/2) with h|h
  · exact Or.inl h
  obtain ⟨G,hG,hc⟩ := sequence B hB
  obtain ⟨k,hk⟩ := same_seeds hc h
  have hp : 1/2 < μ (verdict M init (G k) true) :=
    hk.trans_le (measure_mono (fun _ hm => mem_iInter₂.mp hm.2 k le_rfl))
  exact Or.inr ⟨G k,hG k,other_side (hmeas _ (hG k)) hp⟩


/-- A fair guess, with no terrain readings, attains the bound. -/
def guess : Machine Bool := fun s => Sum.inl s

theorem guess_event (f : Plane → ℝ) (b : Bool) : verdict guess id f b = {b} := by
  ext s
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => simp only [run,reduceCtorEq] at h
    | succ n => simpa only [run,guess,id_eq,Option.some.injEq,Set.mem_singleton_iff] using h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem attainable :
    ∃ m : Measure Bool, IsProbabilityMeasure m ∧ ∀ (f : Plane → ℝ) (b : Bool),
      MeasurableSet (verdict guess id f b) ∧ m (verdict guess id f b) = 1/2 := by
  let m := ((1:ℝ≥0∞)/2) • Measure.dirac true + ((1:ℝ≥0∞)/2) • Measure.dirac false
  refine ⟨m,⟨?_⟩,?_⟩
  · simpa [m, Measure.add_apply, Measure.smul_apply] using ENNReal.add_halves 1
  intro f b
  rw [guess_event]
  refine ⟨measurableSet_singleton b,?_⟩
  cases b <;> simp [m,Measure.add_apply,Measure.smul_apply]

end Fieldwork
end Detours
