import Distribution.Detector
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open Set Filter Topology Metric
noncomputable section
namespace Distribution

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Simultaneous linear interpolation in the closure of a subspace.
This is the elementary linear special case of the approximation argument. -/
theorem linear_correction (L : Submodule ℝ E) (A : E →L[ℝ] V)
    {y : E} (hy : y ∈ closure (L : Set E)) :
    y ∈ closure {z | z ∈ L ∧ A z = A y} := by
  let B : L →ₗ[ℝ] V := A.toLinearMap.comp L.subtype
  obtain ⟨D,hD⟩ := B.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr B.surjective_rangeRestrict)
  obtain ⟨G,hG⟩ := D.exists_extend
  let R := L.subtype.comp G
  have hR : Continuous R := R.continuous_of_finiteDimensional
  have hP (x : E) (hx : x ∈ L) : A (R (A x)) = A x := by
    let u : L := ⟨x,hx⟩
    let v := B.rangeRestrict u
    have h1 : G (B u) = D v := LinearMap.congr_fun hG v
    have h2 : B (D v) = B u := congrArg Subtype.val (LinearMap.congr_fun hD v)
    change B (G (B u)) = B u
    rwa [h1]
  have hPy : A (R (A y)) = A y :=
    closure_minimal (show (L : Set E) ⊆ {x | A (R (A x)) = A x} from fun _ h => hP _ h)
      (isClosed_eq (A.continuous.comp (hR.comp A.continuous)) A.continuous) hy
  let K (x : E) := x + R (A y - A x)
  have hK : Continuous K := continuous_id.add
    (hR.comp (continuous_const.sub A.continuous))
  have hp : K y = y := by simp [K]
  have hs : (L : Set E) ⊆ K ⁻¹' {z | z ∈ L ∧ A z = A y} := by
    intro x hx
    refine ⟨L.add_mem hx (G _).property,?_⟩
    unfold K
    rw [map_sub,map_add,map_sub,hPy,hP _ hx,add_sub_cancel]
  have hh := hK.closure_preimage_subset {z | z ∈ L ∧ A z = A y} (closure_mono hs hy)
  rwa [mem_preimage,hp] at hh

/-- Cutoff allowed to vary with the competing record. -/
def finiteSignals : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) where
  carrier := {f | ∃ J : ℕ, ∀ k ≥ J, f k = 0}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨J,hJ⟩ ⟨K,hK⟩
    exact ⟨max J K, fun k hk => by
      simp [hJ k ((le_max_left _ _).trans hk), hK k ((le_max_right _ _).trans hk)]⟩
  smul_mem' := by
    rintro c x ⟨J,hJ⟩
    exact ⟨J,fun k hk => by simp [hJ k hk]⟩

private theorem finite_approx {y : BoundedContinuousFunction ℕ ℝ} (hy : Tendsto (fun k => y k) atTop (𝓝 0)) :
    y ∈ closure (finiteSignals : Set (BoundedContinuousFunction ℕ ℝ)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hy _ (half_pos he))
  let z (k : ℕ) := if k < M then y k else 0
  have hb (k : ℕ) : ‖z k‖ ≤ ‖y‖ := by
    unfold z
    split
    · exact y.norm_coe_le_norm _
    simp
  let f := BoundedContinuousFunction.ofNormedAddCommGroup z (continuous_of_discreteTopology) ‖y‖ hb
  refine ⟨f, ⟨M,fun k hk => if_neg (not_lt_of_ge hk)⟩,
    lt_of_le_of_lt (BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr ?_) (half_lt_self he)⟩
  intro k
  change dist (y k) (z k) ≤ ε/2
  unfold z
  split
  · simpa using (half_pos he).le
  · exact (hM k (le_of_not_gt (by assumption))).le

private theorem finite_rapid {u : ℕ → ℝ} {M : ℕ} (h : ∀ k ≥ M, u k = 0) :
    Rapid id u := by
  intro d
  obtain ⟨B,hB⟩ := ((finite_Iio M).image (fun k => |u k| * (k:ℝ)^d)).bddAbove
  obtain ⟨J,hJ⟩ := exists_nat_gt B
  refine ⟨J,fun k => ?_⟩
  by_cases hk : k < M
  · exact (hB (mem_image_of_mem _ hk)).trans hJ.le
  simp [h k (le_of_not_gt hk)]

/-- Every parameter of every constructed family survives every finite
linear test on the full bounded sequence. A finite spectral source
suffices to achieve the exact tests at any prescribed positive accuracy. -/
theorem finite_readout {r : ℕ} {N : ℕ → ℕ} {a : ℕ → ℂ → ℂ}
    (h : Modes r N a) (t : ℝ) :
    ∃ y : BoundedContinuousFunction ℕ ℝ, (∀ k, y k = background N a k t) ∧
      ∀ d : ℕ, ∀ A : BoundedContinuousFunction ℕ ℝ →L[ℝ] (Fin d → ℝ),
      ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℝ, Rapid id u ∧ (∃ M : ℕ, ∀ k ≥ M, u k = 0) ∧
      ∃ z : BoundedContinuousFunction ℕ ℝ, (∀ k, z k = heatFactor k * u k) ∧
        A z = A y ∧ dist z y < ε := by
  have ha (k : ℕ) : (fullModes N a k t).re ∈ Icc (0:ℝ) 1 := by
    unfold fullModes
    by_cases he : ∃ m, N m = k
    · obtain ⟨m,rfl⟩ := he
      rw [h.inc.injective.extend_apply]
      have h1 : 1 ≤ (N m:ℝ) := by
        exact_mod_cast ((one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := m+4)).trans (h.size m).le)
      exact ⟨(h.small m t).1,(h.small m t).2.trans
        (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h1) |>.trans_eq one_div_one)⟩
    rw [Function.extend_apply' _ _ _ he]
    simp
  have hy (k : ℕ) : background N a k t ∈ Icc (0:ℝ) (heatFactor k) :=
    ⟨mul_nonneg (Real.exp_pos _).le (ha k).1,
      mul_le_of_le_one_right (Real.exp_pos _).le (ha k).2⟩
  have hb (k : ℕ) : ‖background N a k t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hy k).1]
    exact (hy k).2.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  let y := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun k => background N a k t) continuous_of_discreteTopology 1 hb
  have ht : Tendsto heatFactor atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop))
  have hlim : Tendsto (fun k => y k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ))) ht
      (fun k => (hy k).1) (fun k => (hy k).2)
  refine ⟨y,fun _ => rfl,fun d A ε he => ?_⟩
  obtain ⟨z,⟨⟨M,hM⟩,heq⟩,hd⟩ := Metric.mem_closure_iff.mp
    (linear_correction finiteSignals A (finite_approx hlim)) ε he
  let u (k : ℕ) := z k / heatFactor k
  have hu : ∀ k ≥ M, u k = 0 := fun k hk => by simp [u,hM k hk]
  exact ⟨u,finite_rapid hu,⟨M,hu⟩,z,fun k => (mul_div_cancel₀ (z k)
    (show heatFactor k ≠ 0 from (Real.exp_pos _).ne')).symm,heq,by rwa [dist_comm]⟩

/-- The quantifiers put the set of perfect answers and the positive
tolerance experiment on the same family, with no change of background. -/
theorem one_detector (S : Set ℝ) (r : ℕ) (hs : Fsd S) :
    ∃ N a, Modes r N a ∧ (∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ Matches (background N a) t) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∃ y : BoundedContinuousFunction ℕ ℝ,
      (∀ k, y k = background N a k t) ∧
      ∀ d : ℕ, ∀ A : BoundedContinuousFunction ℕ ℝ →L[ℝ] (Fin d → ℝ),
      ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℝ, Rapid id u ∧ (∃ M : ℕ, ∀ k ≥ M, u k = 0) ∧
      ∃ z : BoundedContinuousFunction ℕ ℝ, (∀ k, z k = heatFactor k * u k) ∧
        A z = A y ∧ dist z y < ε := by
  obtain ⟨N,a,ha,he⟩ := (detector_classification S r).mp hs
  exact ⟨N,a,ha,he,fun t _ => finite_readout ha t⟩

/-- One can even try a different sequence at each polynomial order.
Every cap is uniform over the approximants for that order. Pointwise
convergence of the residual suffices. -/
theorem all_orders {Y : ℕ → ℝ → ℝ} (hc : ∀ k, Continuous (Y k)) (t : ℝ) :
    Matches Y t ↔
      ∀ d : ℕ, ∃ J : ℕ, ∃ T : ℕ → ℝ, ∃ U : ℕ → ℕ → ℝ,
        Tendsto T atTop (𝓝 t) ∧
        (∀ i k, |U i k| * (k:ℝ)^d ≤ J) ∧
        ∀ k, Tendsto (fun i => heatFactor k * U i k - Y k (T i)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨u,hr,he⟩ d
    obtain ⟨J,hJ⟩ := hr d
    refine ⟨J,fun _ => t,fun _ => u,tendsto_const_nhds,fun _ => hJ,fun k => ?_⟩
    simp only [he,sub_self]
    exact tendsto_const_nhds
  intro h
  rw [matches_iff]
  intro d
  obtain ⟨J,T,U,ht,hu,he⟩ := h d
  refine ⟨J,fun k => ?_⟩
  have hf : heatFactor k ≠ 0 := (Real.exp_pos _).ne'
  have hv : Tendsto (fun i => U i k) atTop (𝓝 (Y k t / heatFactor k)) := by
    have hp := ((he k).add (((hc k).tendsto t).comp ht)).div_const (heatFactor k)
    simpa only [Function.comp_def,sub_add_cancel,zero_add,mul_div_cancel_left₀ _ hf] using hp
  exact le_of_tendsto (hv.abs.mul_const ((k:ℝ)^d)) (Eventually.of_forall (fun i => hu i k))

end Distribution
