import MountainPasses.Ridge.Weights.Payout

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

variable {w : ℝ → ℝ} {t : ℝ} {m : Plan w b}
variable {u : Fin (n+1) → ℝ → ℝ}
open Knot

variable {A : Set ℂ} {B : Finset (Fin (n+1))}

theorem component_swap {a : ℂ} (hz : z ∈ A) (ha : a ∈ A) :
    a ∈ connectedComponentIn A z ↔ z ∈ connectedComponentIn A a := by
  constructor
  · intro h;rw [← connectedComponentIn_eq h];exact mem_connectedComponentIn hz
  intro h;rw [← connectedComponentIn_eq h];exact mem_connectedComponentIn ha

/-- Membership in the chosen component is decided by its leaf block
on every open strip. In the boundary collar all strips have joined. -/
structure Block (m : Plan w b) (x : ℝ) (A : Set ℂ) (B : Finset (Fin (n+1))) : Prop where
  cut : x ∈ Icc (0:ℝ) 1
  closed : IsClosed A
  sub : A ⊆ high m.F x
  lanes : ∀ i, ∀ z ∈ lane i, z ∈ A ↔ i ∈ B ∧ x ≤ m.F z
  bottom : x ≤ stop → A = high m.F x ∧ B = Finset.univ

theorem all_peaks (m : Plan w b) (hx : x ≤ stop) (i j : Fin (n+1)) : together b x i j := by
  intro k _
  exact hx.trans (le_trans (by norm_num [stop,base]) (m.low k).1.le)

theorem component_bottom (m : Plan w b) (hx : x ≤ stop) (hz : z ∈ high m.F x) :
    connectedComponentIn (high m.F x) z = high m.F x := by
  have h1 : x ≤ 1 := hx.trans (by norm_num [stop,base])
  refine Subset.antisymm (connectedComponentIn_subset _ _) (fun y hy => ?_)
  obtain ⟨i,hi⟩ := m.has_peak h1 hz
  obtain ⟨j,hj⟩ := m.has_peak h1 hy
  rw [connectedComponentIn_eq hi,
    connectedComponentIn_eq ((m.peak_iff h1 i j).mpr (all_peaks m hx i j)),
    ← connectedComponentIn_eq hj]
  exact mem_connectedComponentIn hy

theorem component_block (m : Plan w b) (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ high m.F x)
    (hB : ∀ i, i ∈ B ↔ (peak i:ℂ) ∈ connectedComponentIn (high m.F x) z) :
    Block m x (connectedComponentIn (high m.F x) z) B := by
  refine ⟨hx,component_closed (isClosed_le continuous_const m.cont) hz,
    connectedComponentIn_subset _ _,?_,?_⟩
  · intro i y hy
    by_cases he : y ∈ high m.F x
    · rw [component_swap hz he,m.lane_iff hx.2 he hy,component_swap (m.peak_high hx.2 i) hz,
        ← hB i,and_iff_left (show x ≤ m.F y from he)]
    exact iff_of_false (fun h => he (connectedComponentIn_subset _ _ h)) (fun h => he h.2)
  intro hl
  have hc := component_bottom m hl hz
  refine ⟨hc,Finset.eq_univ_of_forall fun i => (hB i).mpr ?_⟩
  rw [hc]
  exact m.peak_high hx.2 i

theorem disc_block (m : Plan w b) : Block m 0 disc Finset.univ := by
  have he : disc = high m.F 0 := Set.ext fun z => (m.nonnegative z).symm
  refine ⟨⟨le_rfl,zero_le_one⟩,disc_compact.isClosed,he.subset,?_,fun _ => ⟨he,rfl⟩⟩
  intro i z _
  rw [and_iff_right (Finset.mem_univ _)]
  exact (m.nonnegative z).symm

theorem ae_lane (n : ℕ) : ∀ᵐ z : ℂ, ∃ i : Fin (n+1), z ∈ lane i := by
  have h : ∀ᵐ z : ℂ, ∀ j : Fin n, z.re ≠ gap j := ae_all_iff.mpr fun j => ae_away _
  exact h.mono fun z hz => (ridge_or_gap n z.re).resolve_right (not_exists.mpr hz)

theorem Block.split (h : Block m x A B) (W : ℂ → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ z in A, W z) = ∑ i ∈ B, ∫⁻ z in lane i, (high m.F x).indicator W z := by
  have hh : MeasurableSet (high m.F x) := (m.high_compact h.cut.1).measurableSet
  let f := fun i : Fin (n+1) => (lane i).indicator ((high m.F x).indicator W)
  have hf (i) : Measurable (f i) := (hW.indicator hh).indicator (lane_open i).measurableSet
  simp_rw [← lintegral_indicator (h.closed.measurableSet),
    ← lintegral_indicator (lane_open _).measurableSet]
  change _ = ∑ i ∈ B, ∫⁻ z, f i z
  rw [← lintegral_finset_sum B (fun i _ => hf i)]
  apply lintegral_congr_ae
  filter_upwards [ae_lane n] with z hz
  obtain ⟨i,hi⟩ := hz
  have hoff (j) (hji : j ≠ i) : f j z = 0 :=
    indicator_of_notMem (fun h' : z ∈ lane j => hji (ridge_unique h' hi)) _
  by_cases hb : i ∈ B
  · rw [Finset.sum_eq_single_of_mem i hb (fun j _ => hoff j),show f i z = _ from
      indicator_of_mem hi ((high m.F x).indicator W)]
    by_cases hx : x ≤ m.F z
    · rw [indicator_of_mem ((h.lanes _ _ hi).mpr ⟨hb,hx⟩),
        indicator_of_mem (show z ∈ high m.F x from hx)]
    rw [indicator_of_notMem (fun hz => hx (h.sub hz)),indicator_of_notMem (show z ∉ high m.F x from hx)]
  rw [indicator_of_notMem (fun hz => hb ((h.lanes _ _ hi).mp hz).1)]
  exact (Finset.sum_eq_zero fun j hj => hoff j (by rintro rfl;contradiction)).symm

end MountainPasses.Ridge
