import Distribution.Averages
import Distribution.Readout
import Distribution.Limits

/-! Expected claims in the variables of the questions. This file makes
no assertion about the still-written proofs of the analytic applications. -/
open Set Filter Topology MeasureTheory Distribution Paired
noncomputable section

section Linear
variable {E V U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [ContinuousAdd U]
    [ContinuousSMul ℝ U]

example {P M : Set E} (y : E) (hy : y ∈ P) (conv : Convex ℝ P)
    (bd : ∃ B : ℝ, ∀ x ∈ P, dist x y ≤ B)
    (C : Set U) (j : U →L[ℝ] E) (hc : Convex ℝ C) (hd : P ⊆ closure (j '' C))
    (hm : M ⊆ P)
    (ha : ∀ e : ℝ, 0 < e → ∃ T : U → E, ContinuousOn T C ∧
      ∀ c ∈ C, T c ∈ M ∧ dist (T c) (j c) < e)
    (mix : ∀ z ∈ M, P ⊆ closure {u | u ∈ P ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∃ x ∈ P, z = t • u + (1-t) • x})
    (A : E →L[ℝ] V) :
    ((∃ x ∈ M, A x = A y) ↔ A y ∈ intrinsicInterior ℝ (A '' P)) ∧
      (A y ∈ intrinsicInterior ℝ (A '' P) → y ∈ closure {x | x ∈ M ∧ A x = A y}) :=
  criterion conv hy bd hc hd hm ha mix A

example {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (p q : α →₁[μ] ℝ) (hp : p ∈ densities μ) (hq : q ∈ densities μ)
    (pos : ∀ᵐ x ∂μ, 0 < q x)
    (C : Set U) (j : U →L[ℝ] (α →₁[μ] ℝ)) (hc : Convex ℝ C)
    (hd : densities μ ⊆ closure (j '' C))
    (G : ι → (α →₁[μ] ℝ) → (α →₁[μ] ℝ)) (hg : ∀ i, G i p ∈ densities μ)
    (move : ∀ a ∈ C, ∃ v : U → ι, ContinuousOn (fun c => G (v c) p) C ∧
      ∀ c ∈ C, G (v c) (j a) = j c ∧ dist (G (v c) p) (G (v c) (j a)) ≤ dist p (j a))
    (d : ℕ) (φ : Fin d → α → ℝ) (meas : ∀ i, Measurable (φ i))
    (lim : ∀ i, ∃ B, ∀ x, ‖φ i x‖ ≤ B) (e : ℝ) (he : 0 < e) :
    ∃ i, dist (G i p) q < e ∧ ∀ k,
      (∫ x, φ k x * G i p x ∂μ) = ∫ x, φ k x * q x ∂μ :=
  finite_averages G hp hq pos hc hd hg move d φ meas lim e he
end Linear

-- The entire sequence of observations has to agree with the record.
-- The unknown must obey all the polynomial bounds at the same time.
example (S : Set ℝ) (r : ℕ) :
    (∃ F : ℕ → ℕ → Set ℝ, (∀ n j, IsClosed (F n j)) ∧ (∀ n, Monotone (F n)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ ∀ n, ∃ j, t ∈ F n j) ↔
    ∃ N a, Modes r N a ∧ ∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔
      ∃ u : ℕ → ℝ, (∀ d : ℕ, ∃ J : ℕ, ∀ k : ℕ, |u k| * (k:ℝ)^d ≤ J) ∧
        ∀ k : ℕ, Real.exp (-(k:ℝ)^2) * u k = background N a k t :=
  detector_classification S r

example {S : Set ℝ} (h : Fsd S) (r : ℕ) :
    ∃ (N : ℕ → ℕ) (a : ℕ → ℂ → ℂ), StrictMono N ∧
      (∀ m, 2^(m+4) < N m) ∧ (∀ m, Differentiable ℂ (a m)) ∧
      (∀ (m : ℕ) (z : ℂ), ‖z‖ ≤ (m:ℝ) → ‖a m z‖ ≤ Real.exp (N m)) ∧
      (∀ m (t : ℝ), ((a m t).re:ℂ) = a m t) ∧
      (∀ m (t : ℝ), (a m t).re ∈ Icc (0:ℝ) (1 / (N m:ℝ)^(r+1))) ∧
      ∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ ∀ d : ℕ, ∃ J : ℕ, ∀ m,
          |(a m t).re| * (N m:ℝ)^d ≤ J := by
  obtain ⟨N,a,ha,he⟩ := spectral_realisation h r
  exact ⟨N,a,ha.inc,ha.size,ha.entire,ha.disc,ha.realVal,ha.small,he⟩

-- Fix one background before choosing the parameter or the readings.
example {S : Set ℝ} (hs : Fsd S) (r : ℕ) :
    ∃ N a, Modes r N a ∧ (∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ Matches (background N a) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∃ y : BoundedContinuousFunction ℕ ℝ,
        (∀ k, y k = background N a k t) ∧
        ∀ d : ℕ, ∀ A : BoundedContinuousFunction ℕ ℝ →L[ℝ] (Fin d → ℝ),
        ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℝ, Rapid id u ∧ (∃ M : ℕ, ∀ k ≥ M, u k = 0) ∧
        ∃ z : BoundedContinuousFunction ℕ ℝ,
          (∀ k : ℕ, z k = Real.exp (-(k:ℝ)^2) * u k) ∧
          A z = A y ∧ dist z y < ε :=
  one_detector S r hs

-- Different approximating sequences may be used for the different
-- derivative orders. All frequencies have to converge along each.
example (Y : ℕ → ℝ → ℝ) (h : ∀ k, Continuous (Y k)) (t : ℝ) :
    Matches Y t ↔
      ∀ d : ℕ, ∃ J : ℕ, ∃ T : ℕ → ℝ, ∃ u : ℕ → ℕ → ℝ,
        Tendsto T atTop (𝓝 t) ∧
        (∀ i k, |u i k| * (k:ℝ)^d ≤ J) ∧
        ∀ k : ℕ, Tendsto (fun i => Real.exp (-(k:ℝ)^2) * u i k - Y k (T i)) atTop (𝓝 0) :=
  all_orders h t

open Paired.Sard Missing

example (E : Set ℝ) (hc : IsCompact E) (hn : E.Nontrivial) (hi : E ⊆ Ioo 0 800) (hz : BoxZero E) :
    ∃ μ : Measure ℝ, choices μ = E \ {sInf E} ∧
      ∀ s ∈ Ioo (0:ℝ) 800,
      (∃ H : ℝ, 0 < H ∧ ∃ f : ℕ → Plane → ℝ,
        (∀ n, LocalTerrain (f n) ∧ ∀ p ∈ Sard.inner, ‖fderiv ℝ (fderiv ℝ (f n)) p‖ ≤ H) ∧
        Tendsto (fun n => bestPass (f n)) atTop (𝓝 s) ∧
        ∀ z, Tendsto (fun n => (Measure.map (f n) ground).real (Ioi z)) atTop
          (𝓝 (μ.real (Ioi z)))) ↔ s ∈ choices μ :=
  recovered_survey hc hn hi hz

example :
    ∃ g : Plane → ℝ, LocalTerrain g ∧ bestPass g = 450 ∧
      optimal {s | ∃ f, LocalTerrain f ∧ Measure.map f ground = Measure.map g ground ∧
        bestPass f = s} 425 25 ∧
      ∀ S : Finset ℝ, optimal {s | ∃ f, LocalTerrain f ∧
        (∀ z ∈ S, aboveArea f z = aboveArea g z) ∧ bestPass f = s} 400 400 :=
  survey_radii
