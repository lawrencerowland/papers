import Marginalise

/-! Take one limit of all event weights along a free ultrafilter.
Only finite additivity is used at this stage. Restrict to compact
sets and use the content construction for the Borel measure. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory TopologicalSpace Topology
variable {p : Mass} {out inp : Bool → ℝ} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}
variable {R : Charge}

theorem charges (h : Law out inp p) :
    ∃ R, Probability R ∧ ∀ i w, R (cyl i w) = p w := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let F (n : ℕ) := sample p n (n+n)
  have b (n) : Probability (F n) := prob_sample h _ _
  have g (E : Set World) : ∃ r : ℝ, Tendsto (fun n => F n E) (↑u : Filter ℕ) (𝓝 r) := by
    have k : (↑(u.map (fun n => F n E)) : Filter ℝ) ≤ 𝓟 (Icc 0 1) := by
      apply le_principal_iff.mpr
      change {n | F n E ∈ Icc 0 1} ∈ (↑u : Filter ℕ)
      exact eventually_of_forall fun n =>
        ⟨(b n).pos _,((b n).mono E _ (subset_univ _)).trans_eq (b n).unit⟩
    obtain ⟨x,_,e⟩ := isCompact_Icc.ultrafilter_le_nhds _ k
    exact ⟨x,e⟩
  choose R r using g
  refine ⟨R,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique (r _) (tendsto_const_nhds.congr'
      (eventually_of_forall fun n => (b n).unit.symm))
  · exact fun E => ge_of_tendsto (r E) (eventually_of_forall fun n => (b n).pos E)
  · exact fun E G s => le_of_tendsto_of_tendsto (r E) (r G)
      (eventually_of_forall fun n => (b n).mono E G s)
  · exact fun E G d => tendsto_nhds_unique (r (E ∪ G))
      (((r E).add (r G)).congr' (eventually_of_forall fun n => ((b n).add _ _ d).symm))
  · exact fun E G => le_of_tendsto_of_tendsto (r (E ∪ G)) ((r E).add (r G))
      (eventually_of_forall fun n => (b n).sub E G)
  · intro i w
    have e : (fun n => F n (cyl i w)) =ᶠ[(↑u : Filter ℕ)] fun _ => p w :=
      Eventually.filter_mono (Ultrafilter.of_le _) (longer h i w)
    exact tendsto_nhds_unique (r _) (tendsto_const_nhds.congr' e.symm)

def Probability.content (h : Probability R) : Content World where
  toFun := fun K => ⟨R K,h.pos K⟩
  mono' := fun _ _ u => h.mono _ _ u
  sup_disjoint' := fun _ _ e _ _ => Subtype.ext (h.add _ _ e)
  sup_le' := fun K L => h.sub K L

theorem Probability.value (h : Probability R) {A : Set World} (g : IsClopen A) :
    h.content.measure A = ENNReal.ofReal (R A) := by
  rw [Content.measure_apply _ g.2.measurableSet,Content.outerMeasure_of_isOpen _ _ g.2,
    Content.innerContent_of_isCompact _ g.1.isCompact g.2,ENNReal.ofReal_eq_coe_nnreal (h.pos A)]
  rfl

theorem extension (h : Law out inp p) :
    ∃ μ : Measure World, IsProbabilityMeasure μ ∧
      ∀ i w, μ (cyl i w) = ENNReal.ofReal (p w) := by
  obtain ⟨R,r,k⟩ := charges h
  refine ⟨r.content.measure,⟨?_⟩,fun i w => ?_⟩
  · rw [r.value isClopen_univ,r.unit,ENNReal.ofReal_one]
  · rw [r.value (clopen i w),k]

end Line
end
end Eighteen
