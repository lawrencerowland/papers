import MountainPasses
open MountainPasses MeasureTheory Set
open scoped ENNReal

-- One null set for the law, with all four witnesses allowed to vary inside it.
example (μ : Measure ℝ) [IsFiniteMeasure μ] :
    volume {s : ℝ | ∃ (f : ℂ → ℝ) (ω : ℝ → ℝ) (P Q : ℂ),
      law f = μ ∧ Modulus ω ∧ osgood ω = ⊤ ∧ Regular ω f ∧ InteriorPass f P Q s} = 0 :=
  fixed_law_null μ

-- The endpoints stay fixed in the connected-family assertion.
example (μ : Measure ℝ) [IsFiniteMeasure μ] (P Q : ℂ) (S : Set C(disc, ℝ))
    (hs : IsPreconnected S) (h : ∀ F ∈ S, law (onPlane F) = μ ∧
      InteriorPass (onPlane F) P Q (passHeight (onPlane F) P Q) ∧
      ∃ ω, Modulus ω ∧ osgood ω = ⊤ ∧ Regular ω (onPlane F)) :
    ((fun F => passHeight (onPlane F) P Q) '' S).Subsingleton :=
  fixed_family μ P Q S hs h

-- A concrete check on the unit disc for the linear modulus.
open MountainPasses.Twin

theorem MountainPasses.linearModulusExample :
    (∀ z ∈ disc, terrain id z = (z.re^2 - z.im^2) / 2 - z.re^4) ∧
    (∀ z ∈ disc, terrain id z ≤ 1/16 ∧
      (terrain id z = 1/16 ↔ z = 1/2 ∨ z = -(1/2))) ∧
    passHeight (terrain id) (1/2) (-(1/2)) = 0 := by
  have h : Modulus id :=
    ⟨continuousOn_id, fun _ _ _ _ hle => hle, concaveOn_id (convex_Icc _ _), rfl, rfl⟩
  have U (r : ℝ) : primitive id r = r^2 / 2 := by simp [primitive, integral_id]
  have hp : peak id = 1/2 := by
    apply h.primitive_strict.injOn (Ioo_subset_Icc_self (peak_spec h).1) (by norm_num)
    rw [(peak_spec h).2, U]
    norm_num
  have hc : (peak id : ℂ) = 1/2 := by
    rw [hp]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hx, hy⟩ := coords hz
    rw [terrain, h.even_eq hx, h.even_eq hy, U, U, sq_abs, sq_abs, q]
    ring
  · intro z hz
    simpa only [hc] using summit_values h hz
  · simpa only [hc] using pass_zero h

-- A single family for a named full binary tree, with positions and
-- density functions chosen before any change of the merger heights.
open MountainPasses.Ridge
open scoped ContDiff

section
variable {L V : Type} [Fintype L] [Fintype V]
  {T : Tree L V} {p : V → ℝ} {site : L ⊕ V → ℂ} {u : L → ℝ → ℝ} {w : ℝ → ℝ}

example (hw : Modulus w) (hfin : osgood w < ⊤)
    (hn : T.Named) (hr : T.Rising p) (hord : Function.Injective p)
    (hp : ∀ v, 0 < p v ∧ p v < 1)
    (hs : Function.Injective site) (hd : ∀ v, site v ∈ inside)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (Icc 0 1))
    (hpos : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 < u i t)
    (hsum : ∀ t ∈ Icc (0:ℝ) 1, ∑ i, u i t = 1) :
    ∃ F : (V → ℝ) → ℂ → ℝ,
      Varies w {q | (∀ v, 0 < q v ∧ q v < 1) ∧ ∀ a b, p a < p b → q a < q b} F ∧
      ∀ q, (∀ v, 0 < q v ∧ q v < 1) → (∀ a b, p a < p b → q a < q b) →
        T.Solution w q site u (F q) := by
  obtain ⟨F,hF,h⟩ := Tree.prescribe hw hfin.ne hn hr hord hp hs hd hu hpos hsum
  exact ⟨F,hF,fun q hq ho => h q ⟨hq,ho⟩⟩

open Classical in
example {f : ℂ → ℝ} (H : T.Solution w p site u f)
    (a b : L) (v : V) (hv : T.LCA a b v)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : z ∈ disc) (hz' : t ≤ f z) :
    let C := connectedComponentIn {x ∈ disc | t ≤ f x} z
    passHeight f (site (.inl a)) (site (.inl b)) = p v ∧
    law f = volume.restrict (Icc (0:ℝ) 1) ∧
    (area.restrict C).map f = (volume.restrict (Icc t 1)).withDensity
      (fun y => ENNReal.ofReal (∑ i, if site (.inl i) ∈ C then u i y else 0)) :=
  ⟨(H.walk a b v hv).2.2.1,H.uniform,H.distribution t ht z ⟨hz,hz'⟩⟩
end
