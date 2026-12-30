import FixedPointTheorems.brouwer
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Metric Topology Filter
noncomputable section
namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    {C : Set U} {j : U →L[ℝ] E}
variable {P M : Set E} {p y : E} {A : E →L[ℝ] F} {S : Submodule ℝ F}

/-- The attainable observations contain a neighbourhood of A y relative
to their own affine span. The subspace S is written out for clarity. -/
def Relative (P : Set E) (A : E →L[ℝ] F) (y : E) (S : Submodule ℝ F) : Prop :=
  (∀ x ∈ P, A x - A y ∈ S) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ v ∈ S, ‖v‖ < r → ∃ x ∈ P, A x - A y = v

/-- Continuous approximation on a dense convex parameter space. The approximating
maps need not be affine. Their ranges need not be convex. -/
def Approx (C : Set U) (j : U →L[ℝ] E) (M : Set E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ T : U → E, ContinuousOn T C ∧
    ∀ c ∈ C, T c ∈ M ∧ dist (T c) (j c) < δ

/-- A family of isometries with continuous transport on C has the
approximation property at any point in the closure of the image of C. -/
theorem of_transport {ι : Type*} (g : ι → E → E)
    (hp : p ∈ closure (j '' C))
    (hmove : ∀ a ∈ C, ∃ V : U → ι,
      ContinuousOn (fun c => g (V c) p) C ∧
      ∀ c ∈ C, g (V c) (j a) = j c ∧ dist (g (V c) p) (g (V c) (j a)) ≤ dist p (j a)) :
    Approx C j (range fun i => g i p) := by
  intro δ hδ
  obtain ⟨_,⟨a,ha,rfl⟩,hpa⟩ := Metric.mem_closure_iff.mp hp δ hδ
  obtain ⟨V,hU,hg⟩ := hmove a ha
  refine ⟨fun c => g (V c) p,hU,fun c hc => ⟨⟨V c,rfl⟩,?_⟩⟩
  have h := (hg c hc).2.trans_lt hpa
  rwa [(hg c hc).1] at h

private theorem nearby (conv : Convex ℝ P) (hy : y ∈ P)
    (bound : ∃ D : ℝ, ∀ x ∈ P, dist x y ≤ D)
    (rel : Relative P A y S) {e : ℝ} (he : 0 < e) :
    ∃ R : ℝ, 0 < R ∧ ∀ v ∈ S, ‖v‖ ≤ R →
      ∃ z ∈ P, dist z y < e ∧ A z - A y = v := by
  obtain ⟨D,hD⟩ := bound
  obtain ⟨r,hr,hr'⟩ := rel.2
  have hD0 : 0 ≤ D := (dist_nonneg (x := y) (y := y)).trans (hD y hy)
  let t := min 1 (e / (D + 1))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hte : t * D < e := by
    have h₁ : t * (D + 1) ≤ e :=
      (le_div_iff₀ (by positivity : 0 < D + 1)).mp (min_le_right _ _)
    linarith
  refine ⟨t*r/2,by positivity,?_⟩
  intro v hv hv'
  have hsmall : ‖t⁻¹ • v‖ < r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_lt_iff₀ ht]
    linarith [mul_pos ht hr]
  obtain ⟨x,hx,hAx⟩ := hr' _ (S.smul_mem t⁻¹ hv) hsmall
  refine ⟨(1-t) • y + t • x,conv hy hx (sub_nonneg.mpr ht1) ht.le (by ring),?_,?_⟩
  · have heq : (1-t) • y + t • x - y = t • (x-y) := by
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [dist_eq_norm,heq,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hD x hx) ht.le).trans_lt hte
  · calc
      _ = t • (A x - A y) := by
        rw [map_add,map_smul,map_smul,smul_sub,sub_smul,one_smul]
        abel
      _ = v := by rw [hAx,smul_inv_smul₀ ht.ne']

variable [FiniteDimensional ℝ F] [ContinuousAdd U] [ContinuousSMul ℝ U]

private theorem select_nearby (hC : Convex ℝ C) (dense : P ⊆ closure (j '' C))
    {e R : ℝ} (hR : 0 < R)
    (hx : ∀ v ∈ S, ‖v‖ ≤ R → ∃ z ∈ P, dist z y < e ∧ A z - A y = v) :
    ∃ u : C(↥(closedBall (0:F) R ∩ (S : Set F)), U),
      ∀ v, (u v ∈ C ∧ dist (j (u v)) y < e) ∧ dist (A (j (u v))) (v.val + A y) < R/2 := by
  let K := closedBall (0:F) R ∩ (S : Set F)
  letI : CompactSpace K :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0:F) R).inter_right
      S.closed_of_finiteDimensional)
  let sets (v : K) := (C ∩ (j ⁻¹' ball y e)) ∩ ((A.comp j) ⁻¹' ball (v.val + A y) (R/2))
  have hconv (v : K) : Convex ℝ (sets v) :=
    (hC.inter ((convex_ball _ _).linear_preimage j.toLinearMap)).inter
      ((convex_ball _ _).linear_preimage (A.comp j).toLinearMap)
  refine exists_continuous_forall_mem_convex_of_local_const hconv ?_
  intro v
  obtain ⟨z,hz,hzy,heq⟩ := hx v.val v.property.2
    (by simpa [Metric.mem_closedBall] using v.property.1)
  have hopen : ball y e ∩ (A ⁻¹' ball (v.val + A y) (R/2)) ∈ 𝓝 z := by
    refine inter_mem (isOpen_ball.mem_nhds (Metric.mem_ball.mpr hzy))
      (A.continuous.continuousAt (isOpen_ball.mem_nhds ?_))
    rw [← sub_eq_iff_eq_add.mp heq]
    exact mem_ball_self (half_pos hR)
  obtain ⟨_,⟨c,hc,rfl⟩,hcy,hcv⟩ := ((mem_closure_iff_frequently.mp (dense hz)).and_eventually
    (eventually_mem_set.mpr hopen)).exists
  refine ⟨c,?_⟩
  have ho : Continuous (fun w : K => dist (A (j c)) (w.val + A y)) :=
    continuous_const.dist (continuous_subtype_val.add continuous_const)
  filter_upwards [ho.continuousAt.eventually (gt_mem_nhds
    (show dist (A (j c)) (v.val + A y) < R/2 from hcv))] with w hw
  exact ⟨⟨hc,hcy⟩,hw⟩

/-- Finite exact interpolation in a possibly nonconvex admissible class.
The measurements are frozen before any candidate is selected. -/
theorem interpolate (hP : Convex ℝ P) (hy : y ∈ P)
    (bound : ∃ D : ℝ, ∀ x ∈ P, dist x y ≤ D)
    (hC : Convex ℝ C) (dense : P ⊆ closure (j '' C)) (sub : M ⊆ P)
    (hM : Approx C j M) (rel : Relative P A y S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ M, A z = A y ∧ dist z y < ε := by
  obtain ⟨R,hR,hr⟩ := nearby hP hy bound rel (half_pos hε)
  let K := closedBall (0:F) R ∩ (S : Set F)
  obtain ⟨u,hu⟩ := select_nearby hC dense hR hr
  obtain ⟨η,hη,hη'⟩ := Metric.uniformContinuous_iff.mp A.uniformContinuous (R/2) (half_pos hR)
  obtain ⟨T,hT,ht⟩ := hM (min η (ε/2)) (lt_min hη (half_pos hε))
  let g : K → E := T ∘ u
  have hg : Continuous g := hT.comp_continuous u.continuous (fun v => (hu v).1.1)
  have img (v : K) : g v ∈ M ∧ dist (g v) (j (u v)) < η ∧ dist (g v) (j (u v)) < ε/2 :=
    ⟨(ht _ (hu v).1.1).1,lt_min_iff.mp (ht _ (hu v).1.1).2⟩
  have maps (v : K) : v.val - (A (g v) - A y) ∈ K := by
    refine ⟨?_,S.sub_mem v.property.2 (rel.1 _ (sub (img v).1))⟩
    have e := (dist_triangle (A (g v)) (A (j (u v))) (v.val + A y)).trans_lt
      (add_lt_add (hη' (img v).2.1) (hu v).2)
    rw [add_halves,dist_comm,dist_eq_norm] at e
    rw [Metric.mem_closedBall,dist_zero_right,show v.val - (A (g v) - A y) =
      v.val + A y - A (g v) by abel]
    exact e.le
  let B : C(K,K) := ⟨fun v => ⟨_,maps v⟩,
    (continuous_subtype_val.sub ((A.continuous.comp hg).sub continuous_const)).subtype_mk _⟩
  have cv : Convex ℝ K := (convex_closedBall _ _).inter S.convex
  have cp : IsCompact K := (isCompact_closedBall _ _).inter_right S.closed_of_finiteDimensional
  obtain ⟨v,hv⟩ := brouwer_fixed_point K cv cp
    ⟨0,Metric.mem_closedBall_self hR.le,S.zero_mem⟩ B
  have eq : v.val - (A (g v) - A y) = v.val := congrArg Subtype.val hv
  refine ⟨g v,(img v).1,sub_eq_zero.mp (sub_eq_self.mp eq),?_⟩
  exact (dist_triangle (g v) (j (u v)) y).trans_lt
    ((add_lt_add (img v).2.2 (hu v).1.2).trans_eq (add_halves ε))

end Distribution
