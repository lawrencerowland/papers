import Missing.Background

/-! All stationary points in a patch are on its centre line and stationary
for its own profile. Moving transversely rules out a local maximum. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

namespace Patch
variable (J : Patch) (P : Plan E)

theorem stationary {F : Plane → ℝ} {A : Plane → Plane} {p q : Plane}
    (hf : ContDiff ℝ ∞ F) (hd : fderiv ℝ F p = 0) (ha : ContDiff ℝ ∞ A)
    (hp : A q = p)
    (he : ∀ᶠ z in 𝓝 q, F (A z) = P.Φ (J.height P z.1 z.2)) :
    q.1 = 0 ∧ deriv J.G q.2 = 0 ∧ ¬ IsLocalMax F p := by
  obtain ⟨u,v⟩ := q
  have hu : u = 0 := by
    let c := fun t : ℝ => (t,v)
    have hc : ContDiff ℝ ∞ c := contDiff_id.prodMk contDiff_const
    have hz := path_zero hf hd (ha.comp hc) (u := u) hp
    have hloc : F ∘ A ∘ c =ᶠ[𝓝 u] P.Φ ∘ J.line P v ∘ (fun t => t^2) := by
      exact hc.continuous.continuousAt.eventually he
    have hl := ((J.line_smooth P v).differentiable (by simp) (u^2)).hasDerivAt.comp u
      ((hasDerivAt_id' u).pow 2)
    have hφ := (P.Φ_smooth.differentiable (by simp) (J.line P v (u^2))).hasDerivAt.comp u hl
    have hn := hφ.deriv.symm.trans (hloc.deriv_eq.symm.trans hz)
    have ht := (mul_eq_zero.mp hn).resolve_left (P.Φ_speed _).ne'
    have he' := (mul_eq_zero.mp ht).resolve_left (J.line_speed P v _).ne'
    simpa using he'
  subst u
  let d := fun t : ℝ => ((0:ℝ),t)
  have hd' : ContDiff ℝ ∞ d := contDiff_const.prodMk contDiff_id
  have hz := path_zero hf hd (ha.comp hd') (u := v) hp
  have hv : F ∘ A ∘ d =ᶠ[𝓝 v] P.Φ ∘ J.G := by
    filter_upwards [(hd'.continuous.continuousAt (x := v)).eventually he] with y hy
    change F (A (0,y)) = P.Φ (J.height P 0 y) at hy
    rwa [J.core P (by norm_num : (0:ℝ)^2 ≤ 1),zero_pow (by decide : 2 ≠ 0),zero_add] at hy
  have hG := (P.Φ_smooth.differentiable (by simp) (J.G v)).hasDerivAt.comp v
    (J.sg.differentiable (by simp) v).hasDerivAt
  have hn := hG.deriv.symm.trans (hv.deriv_eq.symm.trans hz)
  refine ⟨rfl,(mul_eq_zero.mp hn).resolve_left (P.Φ_speed _).ne',?_⟩
  intro hm
  rw [← hp] at hm
  let c := fun t : ℝ => (t,v)
  have hc : Continuous c := continuous_id.prodMk continuous_const
  have hloc : IsLocalMax (fun t : ℝ => P.Φ (J.line P v (t^2))) 0 := by
    have h := (hm.comp_continuous (ha.continuous.continuousAt (x := (0,v)))).comp_continuous (g := c) (b := 0)
      (hc.continuousAt (x := 0))
    exact h.congr ((hc.continuousAt (x := 0)).eventually he)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, P.Φ (J.line P v (t^2)) ≤ P.Φ (J.line P v (0^2)) :=
    (show ∀ᶠ t : ℝ in 𝓝 0, P.Φ (J.line P v (t^2)) ≤ P.Φ (J.line P v (0^2)) from
      hloc).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hle⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hsmall).exists
  have ht' : 0 < t := ht
  have hstrict := strictMono_of_deriv_pos (J.line_speed P v)
  exact (P.Φ_strict (hstrict (by simpa using sq_pos_of_pos ht' : (0:ℝ)^2 < t^2))).not_ge hle

end Patch

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

theorem central_critical (hp : p ∈ central) (hd : fderiv ℝ W.hill p = 0) :
    (P.nearXY p).1 = 0 ∧ deriv W.R (P.nearXY p).2 = 0 ∧ ¬ IsLocalMax W.hill p := by
  apply W.firstPatch.stationary P W.hill_smooth hd P.nearInv_smooth (P.inverse_near p)
  have hm : P.nearInv (P.nearXY p) ∈ central := by rwa [P.inverse_near]
  filter_upwards [P.nearInv_smooth.continuous.continuousAt (central_open.mem_nhds hm)]
    with q hq
  rw [W.central_eq hq,P.near_inverse]

theorem remote_critical (hp : p ∈ remote) (hd : fderiv ℝ W.hill p = 0) :
    (P.farXY p).1 = 0 ∧ deriv W.T (P.farXY p).2 = 0 ∧ ¬ IsLocalMax W.hill p := by
  apply W.secondPatch.stationary P W.hill_smooth hd P.farInv_smooth (P.inverse_far p)
  have hm : P.farInv (P.farXY p) ∈ remote := by rwa [P.inverse_far]
  filter_upwards [P.farInv_smooth.continuous.continuousAt (remote_open.mem_nhds hm)]
    with q hq
  rw [W.remote_eq hq,P.far_inverse]

theorem left_peak :
    W.hill (-1,-1) = 800 ∧ W.hill =ᶠ[𝓝 (-1,-1)] P.fixed := by
  simpa only [track_left] using W.ridge (by norm_num : |(-1:ℝ)| = 1)
theorem right_peak :
    W.hill (1,1) = 800 ∧ W.hill =ᶠ[𝓝 (1,1)] P.fixed := by
  simpa only [track_right] using W.ridge (by norm_num : |(1:ℝ)| = 1)

open TwoSummits

theorem local_peak (he : W.hill p = 800) (hh : W.hill =ᶠ[𝓝 p] P.fixed) :
    IsLocalMaxOn W.hill frame p := by
  have hb : ∀ᶠ q in 𝓝 p, W.hill q ≤ W.hill p := by
    filter_upwards [hh] with q h
    rw [he,h]
    exact fixed_bound P _
  exact hb.filter_mono nhdsWithin_le_nhds

theorem maxima (hp : p ∈ frame) : IsLocalMaxOn W.hill frame p ↔
    p = (-1,-1) ∨ p = (1,1) := by
  constructor
  · intro hm
    have hi : p ∈ Sard.inner := by
      by_contra hn
      have hmove {u t : ℝ} (hu : u ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
          (1-t)*u ∈ Ioo (-2:ℝ) 2 := by
        constructor <;> linarith [mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr ht.2.le),
          mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht.2.le),ht.1]
      have hx : p.1 ∈ strip := ⟨hp.1.1,hp.2.1⟩
      have hy : p.2 ∈ strip := ⟨hp.1.2,hp.2.2⟩
      obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*p.1,(1-t)*p.2))
        (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove hx hu,hmove hy hu⟩)
      rw [W.rim hp hn] at hb
      exact (W.positive ⟨hmove hx ht,hmove hy ht⟩).not_ge hb
    have hl := hm.isLocalMax (mem_of_superset (inner_open.mem_nhds hi) inner_sub)
    have hd := hl.fderiv_eq_zero
    by_cases hc : p ∈ central
    · exact ((W.central_critical hc hd).2.2 hl).elim
    by_cases hr : p ∈ remote
    · exact ((W.remote_critical hr hd).2.2 hl).elim
    exact P.fixed_critical hi hc ((W.outside hc hr).fderiv_eq.symm.trans hd)
  rintro (rfl|rfl)
  · exact W.local_peak W.left_peak.1 W.left_peak.2
  exact W.local_peak W.right_peak.1 W.right_peak.2

theorem admissible : Admissible W.hill :=
  ⟨W.hill_smooth, fun _ hp => W.rim hp,fun _ hi => W.positive hi,
    W.left_peak.1,W.right_peak.1,fun _ hp => W.maxima hp⟩

end Cut

end Missing
