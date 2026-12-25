import MountainPasses.Ridge.Weights.SliceBox

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {w : ℝ → ℝ}

variable {t : ℝ} {a : ℂ}

variable {u : Fin (n+1)}

variable {G : ℂ → ℝ} {A : Set ℂ} {p q : ℂ → ℝ} {d e : ℝ → ℝ}

theorem restrict_congr {X : Type} [MeasurableSpace X] {μ : Measure X} {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) {u : X → ℝ≥0∞}
    (h : ∀ x, u x ≠ 0 → (x ∈ s ↔ x ∈ t)) :
    (∫⁻ x in s, u x ∂μ) = ∫⁻ x in t, u x ∂μ := by
  rw [← lintegral_indicator hs,← lintegral_indicator ht]
  apply lintegral_congr
  intro x
  by_cases hx : u x = 0
  · simp [indicator,hx]
  by_cases hu : x ∈ s
  · rw [indicator_of_mem hu,indicator_of_mem ((h x hx).mp hu)]
  rw [indicator_of_notMem hu,indicator_of_notMem (mt (h x hx).mpr hu)]

namespace Window

def vertical : XY ≃L[ℝ] ℂ := xy.symm
def horizontal : XY ≃L[ℝ] ℂ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans xy.symm

theorem vertical_volume : MeasurePreserving vertical volume volume :=
  Complex.volume_preserving_equiv_real_prod.symm

theorem horizontal_volume : MeasurePreserving horizontal volume volume := by
  have h : MeasurePreserving (Prod.swap : XY → XY) volume volume :=
    Measure.measurePreserving_swap
  exact vertical_volume.comp h

theorem vertical_vec : vertical (0,1) = Complex.I := by
  simp [vertical,xy,Complex.equivRealProdCLM_symm_apply]
theorem horizontal_vec : horizontal (0,1) = 1 := by
  change xy.symm (1,0) = _
  simp [xy,Complex.equivRealProdCLM_symm_apply]

theorem sample_from_box (hG : Continuous G) (ht : ∀ z, G z ≤ 1)
    (L : XY ≃L[ℝ] ℂ) (hL : MeasurePreserving L volume volume) (s : Fin (n+1) → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i))
    (he : ∀ q : XY, L q ∈ A → ∀ i : Fin (n+1), L q ∈ lane i ↔ q.1 ∈ s i)
    (hz : ∀ᶠ y in 𝓝 z, y ∈ A ∧ ContDiffAt ℝ ∞ G y)
    (hd : fderiv ℝ G z (L (0,1)) ≠ 0) :
    ∃ k : Sample G n, 0 < k.wt z ∧ (∀ y ∉ A, k.wt =ᶠ[𝓝 y] fun _ => 0) ∧
      ∀ i, s i = univ → 0 < k.den i (G z) := by
  let H := G ∘ L
  let p := L.symm z
  have hp : L p = z := L.apply_symm_apply _
  have hc : Continuous H := hG.comp L.continuous
  have hu : ∀ᶠ q in 𝓝 p, q ∈ L ⁻¹' A ∧ ContDiffAt ℝ ∞ H q := by
    filter_upwards [(L.continuous.tendsto' p z hp).eventually hz] with q hq
    exact ⟨hq.1,hq.2.comp q L.contDiff.contDiffAt⟩
  have hv : speed H p ≠ 0 := by
    have hh : DifferentiableAt ℝ G (L p) := by rw [hp];exact Jet.d (mem_of_mem_nhds hz).2
    rw [speed,show H = G ∘ L from rfl,fderiv_comp p hh L.differentiableAt,
      ContinuousLinearMap.comp_apply,L.hasFDerivAt.fderiv,hp]
    exact hd
  obtain ⟨B⟩ := exists_box hc hu hv
  let w := B.wt ∘ L.symm
  let D := fun i t => B.mass (s i)*B.height t
  have h1 : ∀ q, H q ≤ 1 := fun _ => ht _
  have hi (i) : Slices G (lane i) w (D i) := by
    intro g hg
    rw [← hL.setLIntegral_comp_preimage_emb L.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    simp only [w,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
    refine Eq.trans ?_ (B.rectangle hc h1 (s i) g hg)
    apply restrict_congr ((lane_open i).measurableSet.preimage hL.measurable)
      ((hs _).prod MeasurableSet.univ)
    intro q hq
    have hr : q ∈ B.rect := by
      by_contra hn
      simp [B.zero hn] at hq
    exact (he q (B.inclusion hr) i).trans (by simp)
  let k : Sample G n := {
    wt := w
    den := D
    smooth := (B.smooth hc).comp L.symm.contDiff
    nonneg := fun _ => B.nn _
    den_sm := fun _ => contDiff_const.mul B.height.contDiff
    den_nn := fun _ _ => mul_nonneg (B.mass_nn _) B.height.nonneg
    gives := hi }
  refine ⟨k,B.positive,?_,?_⟩
  · intro y hy
    have hn : L.symm y ∉ B.rect := by
      intro he
      exact hy (by simpa using (show L (L.symm y) ∈ A from B.inclusion he))
    exact (B.off hn).comp_tendsto L.symm.continuous.continuousAt
  intro i hh
  change 0 < B.mass (s i)*B.height (G z)
  rw [hh,show G z = H p by rw [show H = G ∘ L from rfl,Function.comp_apply,hp],
    B.height.one_of_mem_closedBall (mem_closedBall_self B.height.rIn_pos.le),mul_one]
  exact B.mass_pos

theorem one_strip (hG : Continuous G) (ht : ∀ z, G z ≤ 1)
    (hz : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ G y) (hi : z ∈ lane i)
    (hd : fderiv ℝ G z ≠ 0) :
    ∃ k : Sample G n, 0 < k.wt z ∧ k.ForLeaf i ∧ 0 < k.den i (G z) := by
  have choose : ∃ L : XY ≃L[ℝ] ℂ,
      MeasurePreserving L volume volume ∧ fderiv ℝ G z (L (0,1)) ≠ 0 := by
    by_cases he : fderiv ℝ G z Complex.I ≠ 0
    · exact ⟨vertical,vertical_volume,by rwa [vertical_vec]⟩
    refine ⟨horizontal,horizontal_volume,?_⟩
    rw [horizontal_vec]
    intro h
    apply hd
    apply ContinuousLinearMap.ext
    intro y
    have hh : y.re • (1:ℂ)+y.im • Complex.I = y := by
      rw [Complex.real_smul,mul_one,Complex.real_smul,Complex.re_add_im]
    calc
      _ = fderiv ℝ G z (y.re • (1:ℂ)+y.im • Complex.I) := by rw [hh]
      _ = _ := by rw [map_add,map_smul,map_smul,h,not_not.mp he,smul_zero,smul_zero,zero_add];rfl
  obtain ⟨L,hL,hd⟩ := choose
  let s := fun j => if j = i then (univ : Set ℝ) else ∅
  have he (q : XY) (hq : L q ∈ lane i) (j : Fin (n+1)) : L q ∈ lane j ↔ q.1 ∈ s j := by
    by_cases hj : j = i
    · simp [hj,hq,s]
    simp [s,hj]
    exact fun hh => hj (ridge_unique hh hq)
  obtain ⟨k,hk,hk',hki⟩ := sample_from_box hG ht L hL s
    (fun j => by unfold s;split <;> simp) he (((lane_open i).eventually_mem hi).and hz) hd
  exact ⟨k,hk,hk',hki i (by simp [s])⟩

theorem across (n : ℕ) (hG : Continuous G) (ht : ∀ z, G z ≤ 1)
    (hz : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ G y) (hd : fderiv ℝ G z Complex.I ≠ 0) :
    ∃ k : Sample G n, 0 < k.wt z := by
  obtain ⟨k,hk,_⟩ := sample_from_box (A := univ) hG ht vertical vertical_volume
    (@ridge n) (fun i => (ridge_open i).measurableSet) (fun _ _ _ => Iff.rfl)
    (hz.mono fun _ h => ⟨mem_univ _,h⟩) (by rwa [vertical_vec])
  exact ⟨k,hk⟩

end Window

theorem Plan.off_critical (m : Plan w b) (h : ∀ j : Fin n, z ≠ gap j) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ m.F y :=
  (eventually_all.mpr fun j => eventually_ne_nhds (h j)).mono fun _ hy => m.smooth hy

theorem Plan.regular_sample (m : Plan w b) (h : ∀ v : Mark n, z ≠ mark v) :
    ∃ k : Sample m.F n, 0 < k.wt z := by
  have hn := m.off_critical (z := z) fun j => h (.inr j)
  rcases ridge_or_gap n z.re with ⟨i,hi⟩|⟨j,hj⟩
  · obtain ⟨p,hp,_⟩ := Window.one_strip m.cont m.top hn (show z ∈ lane i from hi)
      (mt (m.critical z).mp (not_exists.mpr h))
    exact ⟨p,hp⟩
  exact Window.across n m.cont m.top hn (m.vertical hj (h (.inr j)))

end MountainPasses.Ridge
