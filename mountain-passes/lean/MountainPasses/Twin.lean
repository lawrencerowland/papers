import MountainPasses.Law
import MountainPasses.Radial

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient

namespace MountainPasses

/-! A direct separable example for §4. Its horizontal potential is q(E(x)),
where q(u) = u − 4u² and E(t) = U(|t|) on the unit interval. -/

namespace Twin

def q (u : ℝ) := u - 4 * u^2
def terrain (ω : ℝ → ℝ) (z : ℂ) := q (evenU ω z.re) - evenU ω z.im
def dx (ω : ℝ → ℝ) (x : ℝ) := (1 - 8 * evenU ω x) * oddSlope ω x
def peak (ω : ℝ → ℝ) := radius ω (1 / 8)

theorem q_max (u : ℝ) : q u ≤ 1/16 := by
  unfold q
  nlinarith [sq_nonneg (u-1/8)]

theorem q_eq_max {u : ℝ} : q u = 1/16 ↔ u = 1/8 := by
  constructor
  · intro he
    unfold q at he
    nlinarith [sq_nonneg (u-1/8)]
  · rintro rfl
    norm_num [q]

theorem q_le (u : ℝ) : q u ≤ u := sub_le_self _ (by positivity)

theorem q_diff (u v : ℝ) : q u - q v = (u-v) * (1 - 4 * (u+v)) := by
  unfold q
  ring

theorem q_strict : StrictMonoOn q (Icc 0 (1/8)) := by
  intro a _ b hb hab
  rw [← sub_pos, q_diff]
  exact mul_pos (sub_pos.mpr hab) (by linarith [hb.2])

theorem q_small {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3/16) : u/4 ≤ q u := by
  unfold q
  nlinarith

theorem coords {z : ℂ} (hz : z ∈ disc) : |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  have hn : ‖z‖ ≤ 1 := by simpa [disc] using hz
  exact ⟨(Complex.abs_re_le_norm z).trans hn, (Complex.abs_im_le_norm z).trans hn⟩

@[simp] theorem terrain_zero (ω : ℝ → ℝ) : terrain ω 0 = 0 := by simp [terrain,q]

variable {ω : ℝ → ℝ} (h : Modulus ω)
include h

theorem peak_spec : peak ω ∈ Ioo (0:ℝ) 1 ∧ primitive ω (peak ω) = 1/8 :=
  h.radius_spec (by norm_num) (by linarith [h.half_le])

theorem peak_inside : (peak ω : ℂ) ∈ inside ∧ -(peak ω : ℂ) ∈ inside := by
  have hs := (peak_spec h).1
  simp [inside, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1, hs.2]

theorem peak_iff {t : ℝ} (ht : |t| ≤ 1) : evenU ω t = 1/8 ↔ |t| = peak ω := by
  obtain ⟨hp,hp'⟩ := peak_spec h
  rw [h.even_eq ht, ← hp']
  exact h.primitive_strict.injOn.eq_iff ⟨abs_nonneg _,ht⟩ (Ioo_subset_Icc_self hp)

theorem c1 : ContDiff ℝ 1 (terrain ω) := by
  have hr := h.even_c1.comp Complex.reCLM.contDiff
  have hi := h.even_c1.comp Complex.imCLM.contDiff
  exact (hr.sub (contDiff_const.mul (hr.pow 2))).sub hi

theorem deriv (z : ℂ) : fderiv ℝ (terrain ω) z =
    dx ω z.re • Complex.reCLM - oddSlope ω z.im • Complex.imCLM := by
  have hd := h.even_deriv z.re
  have hq : HasDerivAt (fun t => q (evenU ω t)) (dx ω z.re) z.re := by
    have hh := hd.sub ((hd.pow 2).const_mul 4)
    rw [dx,show (1 - 8 * evenU ω z.re) * oddSlope ω z.re =
      oddSlope ω z.re - 4 * ((↑(2:ℕ) : ℝ) * evenU ω z.re ^ (2-1:ℕ) *
        oddSlope ω z.re) by norm_num; ring]
    exact hh
  have hx := hq.comp_hasFDerivAt (f := Complex.reCLM) z Complex.reCLM.hasFDerivAt
  have hy := (h.even_deriv z.im).comp_hasFDerivAt (f := Complex.imCLM) z
    Complex.imCLM.hasFDerivAt
  exact (hx.sub hy).fderiv

theorem dx_osc {t u d : ℝ} (ht : |t| ≤ 1) (hd : |t-u| ≤ d) (hd' : d ≤ 1) :
    |dx ω t - dx ω u| ≤ 22 * ω d := by
  have hω := h.id_le ⟨(abs_nonneg _).trans hd,hd'⟩
  have hpos := ((abs_nonneg _).trans hd).trans hω
  have hx : |1 - 8 * evenU ω t| ≤ 7 := by
    rw [abs_le]
    constructor <;> linarith [h.even_nonneg ht,h.even_le ht]
  have hi := h.slope_modulus hd hd'
  have hj := (h.even_lipschitz t u).trans (hd.trans hω)
  have he : dx ω t - dx ω u =
      (1-8*evenU ω t)*(oddSlope ω t - oddSlope ω u) -
      8 * (evenU ω t - evenU ω u) * oddSlope ω u := by unfold dx; ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have h1 := mul_le_mul hx hi (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 8))
    (h.slope_bdd u) (abs_nonneg _) (by positivity)
  linarith

theorem gradient_control {z w : ℂ} (hz : z ∈ disc) (hd : dist z w ≤ 1) :
    ‖∇ (terrain ω) z - ∇ (terrain ω) w‖ ≤ 24 * ω (dist z w) := by
  have hx : |z.re - w.re| ≤ dist z w := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hy : |z.im - w.im| ≤ dist z w := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have h1 := dx_osc h (coords hz).1 hx hd
  have h2 := h.slope_modulus hy hd
  have hr : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one
    (fun z => by simpa using Complex.abs_re_le_norm z)
  have hi : ‖Complex.imCLM‖ ≤ 1 := Complex.imCLM.opNorm_le_bound zero_le_one
    (fun z => by simpa using Complex.abs_im_le_norm z)
  rw [gradient,gradient, ← map_sub,LinearIsometryEquiv.norm_map,deriv h,deriv h,
    sub_sub_sub_comm, ← sub_smul, ← sub_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hr).trans h1)
    ((mul_le_of_le_one_right (abs_nonneg _) hi).trans h2)).trans_eq (by ring)

theorem regular : Regular ω (terrain ω) :=
  ⟨(c1 h).continuous.continuousOn,(c1 h).contDiffOn,24,
    fun _ hz _ _ hd => gradient_control h (inside_subset hz) hd⟩

private theorem axis_peaks {z : ℂ} (hz : z ∈ disc) :
    (evenU ω z.re = 1/8 ∧ z.im = 0) ↔ z = (peak ω : ℂ) ∨ z = -(peak ω : ℂ) := by
  rw [peak_iff h (coords hz).1,abs_eq (peak_spec h).1.1.le]
  simp only [Complex.ext_iff,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,
    Complex.neg_im,neg_zero,or_and_right]

theorem summit_values {z : ℂ} (hz : z ∈ disc) :
    terrain ω z ≤ 1/16 ∧ (terrain ω z = 1/16 ↔
      z = (peak ω : ℂ) ∨ z = -(peak ω : ℂ)) := by
  have hy := (coords hz).2
  have hm := q_max (evenU ω z.re)
  have hn := h.even_nonneg hy
  rw [terrain, ← axis_peaks h hz, ← q_eq_max, ← h.even_zero_iff hy]
  constructor
  · linarith
  constructor
  · intro he
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨he,h0⟩
    rw [he,h0,sub_zero]

theorem critical_iff {z : ℂ} (hz : z ∈ disc) :
    ∇ (terrain ω) z = 0 ↔ z = 0 ∨ z = (peak ω : ℂ) ∨ z = -(peak ω : ℂ) := by
  rw [gradient, LinearIsometryEquiv.map_eq_zero_iff,deriv h]
  have he :
      dx ω z.re • Complex.reCLM - oddSlope ω z.im • Complex.imCLM = 0 ↔
        dx ω z.re = 0 ∧ oddSlope ω z.im = 0 := by
    constructor
    · intro he
      have hx := DFunLike.congr_fun he (1 : ℂ)
      have hy := DFunLike.congr_fun he Complex.I
      simpa using And.intro hx hy
    · rintro ⟨hx,hy⟩
      rw [hx,hy,zero_smul,zero_smul,sub_zero]
  rw [he,dx,mul_eq_zero,h.slope_zero_iff (coords hz).1,h.slope_zero_iff (coords hz).2,
    ← axis_peaks h hz, Complex.ext_iff (z := z) (w := 0),Complex.zero_re,Complex.zero_im]
  have ha : 1 - 8 * evenU ω z.re = 0 ↔ evenU ω z.re = 1/8 := by constructor <;> intro <;> linarith
  rw [ha,or_comm,or_and_right]

theorem boundary_neg {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) : terrain ω z < 0 := by
  have hn : ‖z‖ = 1 := by simpa using hz
  have he := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,hn] at he
  have hz' : z ∈ disc := by simpa [disc] using hn.le
  have hx := h.even_sq (coords hz').1
  have hy := h.even_sq (coords hz').2
  unfold terrain
  by_cases hbig : 1/4 < evenU ω z.re
  · unfold q
    nlinarith [h.even_nonneg (coords hz').2]
  · nlinarith [q_max (evenU ω z.re)]

theorem peaks_ne : (peak ω : ℂ) ≠ -(peak ω : ℂ) := by
  rw [← Complex.ofReal_neg, Ne, Complex.ofReal_inj]
  linarith [(peak_spec h).1.1]

/-- Strict local peaks, despite sharing the same global maximum. -/
theorem strict_peaks :
    (∀ᶠ z in 𝓝[≠] (peak ω : ℂ), terrain ω z < terrain ω (peak ω : ℂ)) ∧
    (∀ᶠ z in 𝓝[≠] (-(peak ω : ℂ)), terrain ω z < terrain ω (-(peak ω : ℂ))) := by
  obtain ⟨hp,hq⟩ := peak_inside h
  have hpv := (summit_values h (inside_subset hp)).2.mpr (Or.inl rfl)
  have hqv := (summit_values h (inside_subset hq)).2.mpr (Or.inr rfl)
  constructor
  · filter_upwards [nhdsWithin_le_nhds (inside_open.mem_nhds hp),
      nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (peaks_ne h)),
      self_mem_nhdsWithin] with z hz hzq hzp
    rw [hpv]
    obtain ⟨hl,he⟩ := summit_values h (inside_subset hz)
    exact lt_of_le_of_ne hl (fun heq => (he.mp heq).elim hzp hzq)
  · filter_upwards [nhdsWithin_le_nhds (inside_open.mem_nhds hq),
      nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (peaks_ne h).symm),
      self_mem_nhdsWithin] with z hz hzp hzq
    rw [hqv]
    obtain ⟨hl,he⟩ := summit_values h (inside_subset hz)
    exact lt_of_le_of_ne hl (fun heq => (he.mp heq).elim hzp hzq)

theorem bridge :
    JoinedIn (high (terrain ω) 0) (peak ω : ℂ) (-(peak ω : ℂ)) := by
  have hp := (peak_spec h).1
  have hle : -peak ω ≤ peak ω := by linarith [hp.1]
  have hc := ((convex_Icc (𝕜 := ℝ) (-peak ω) (peak ω)).isPathConnected
    ⟨_,left_mem_Icc.mpr hle⟩).image Complex.continuous_ofReal
  refine (hc.joinedIn _ ⟨_,right_mem_Icc.mpr hle,rfl⟩
    _ ⟨_,left_mem_Icc.mpr hle,Complex.ofReal_neg _⟩).mono ?_
  rintro _ ⟨t,ht,rfl⟩
  have ht' := abs_le.mpr ht
  have ht1 := ht'.trans hp.2.le
  have htu : evenU ω t ≤ 1/8 := by
    rw [h.even_eq ht1]
    exact (h.primitive_strict.monotoneOn ⟨abs_nonneg t,ht1⟩
      (Ioo_subset_Icc_self hp) ht').trans_eq (peak_spec h).2
  have hn := h.even_nonneg ht1
  refine ⟨by simpa [disc,Complex.norm_real,Real.norm_eq_abs] using ht1, ?_⟩
  change 0 ≤ terrain ω (t:ℂ)
  rw [terrain,Complex.ofReal_re,Complex.ofReal_im,evenU_zero,sub_zero]
  exact (div_nonneg hn (by norm_num : (0:ℝ) ≤ 4)).trans (q_small hn (by linarith))

theorem pass_zero : passHeight (terrain ω) (peak ω : ℂ) (-(peak ω : ℂ)) = 0 := by
  have hp := (peak_spec h).1.1
  obtain ⟨hp',hq'⟩ := peak_inside h
  have hf := (c1 h).continuous.continuousOn (s := disc)
  apply le_antisymm
  · apply csSup_le (minima_nonempty hf (inside_subset hp') (inside_subset hq'))
    rintro m ⟨γ,hγ,hm⟩
    obtain ⟨z,hz,hz0⟩ := (isPreconnected_range γ.continuous).intermediate_value
      (show -(peak ω : ℂ) ∈ range γ from ⟨1,γ.target⟩)
      (show (peak ω : ℂ) ∈ range γ from ⟨0,γ.source⟩)
      Complex.continuous_re.continuousOn
      (show (0:ℝ) ∈ Icc (-(peak ω : ℂ)).re (peak ω : ℂ).re from
        ⟨by simp [hp.le], by simp [hp.le]⟩)
    have hv := hm.2 (mem_image_of_mem (terrain ω) hz)
    rw [terrain,hz0,evenU_zero,show q 0 = 0 by norm_num [q]] at hv
    exact hv.trans (sub_nonpos.mpr (h.even_nonneg (coords (hγ hz)).2))
  · obtain ⟨γ,hγ⟩ := bridge h
    have hsub : range γ ⊆ disc := range_subset_iff.mpr (fun t => (hγ t).1)
    obtain ⟨m,hm⟩ := ((isCompact_range γ.continuous).image_of_continuousOn
      (hf.mono hsub)).exists_isLeast ((range_nonempty γ).image (terrain ω))
    refine le_trans ?_ (le_csSup (minima_bdd _ _ _) ⟨γ,hsub,hm⟩)
    obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hm.1
    exact (hγ t).2

theorem interior_pass :
    InteriorPass (terrain ω) (peak ω : ℂ) (-(peak ω : ℂ)) 0 := by
  obtain ⟨hp,hq⟩ := peak_inside h
  refine ⟨hp,hq,peaks_ne h,(pass_zero h).symm,?_,?_,?_⟩
  · rw [(summit_values h (inside_subset hp)).2.mpr (Or.inl rfl)]
    norm_num
  · rw [(summit_values h (inside_subset hq)).2.mpr (Or.inr rfl)]
    norm_num
  · rintro ⟨z,hz,he⟩
    exact (boundary_neg h hz).ne he

end Twin
end MountainPasses
