import Water.Arcs

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

/-! A single lower bound for both kinds of radial scale, including
moduli which are nearly constant between r/32 and r. -/

variable {ω : ℝ → ℝ} {f : ℂ → ℝ} {P x : ℂ} {s d r M ε : ℝ}

structure Budget (ω : ℝ → ℝ) (M : ℝ) (f : ℂ → ℝ) : Prop where
  cont : ContinuousOn f disc
  c1 : ContDiffOn ℝ 1 f inside
  grad : ∀ x ∈ inside, ∀ y ∈ inside, dist x y ≤ 1 →
    ‖∇ f x - ∇ f y‖ ≤ M * ω (dist x y)

theorem Budget.derivatives (h : Budget ω M f)
    {y z : ℂ} (hy : y ∈ inside) (hz : z ∈ inside) (hd : dist y z ≤ 1) :
    ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ M * ω (dist y z) := by
  have hc := h.grad y hy z hz hd
  rw [gradient,gradient,← map_sub,LinearIsometryEquiv.norm_map] at hc
  exact hc

theorem vel_norm (x : ℂ) (hr : 0 < r) (a : ℝ) : ‖vel x r a‖ = r := by
  rw [vel,norm_mul,Complex.norm_I,mul_one,← dist_eq_norm]
  exact mem_sphere.mp (point_mem x hr.le a)

theorem chord (x : ℂ) (hr : 0 < r) (a b : ℝ) :
    dist (point x r b) (point x r a) ≤ r * |b-a| := by
  have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := point x r) (C := r) (fun t _ => (hasDeriv_point x r t).differentiableAt)
    (fun t _ => by rw [(hasDeriv_point x r t).deriv,vel_norm x hr]) (mem_univ a) (mem_univ b)
  rwa [Real.norm_eq_abs,← dist_eq_norm] at hh

theorem Budget.on_circle (h : Budget ω M f) (hx : x ∈ inside)
    (hz : fderiv ℝ f x = 0) (hi : sphere x r ⊆ inside) (hr' : r ≤ 1) :
    ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ M * ω r := by
  intro y hy
  have hd := mem_sphere.mp hy
  have h' := h.derivatives (hi hy) hx (hd.trans_le hr')
  rwa [hd,hz,sub_zero] at h'

theorem variation (h : Budget ω M f) (hw : Modulus ω) (hM : 0 < M)
    (hr : 0 < r) (hr' : r ≤ 1) (hi : sphere x r ⊆ inside)
    (hb : ∀ y ∈ sphere x r, ‖fderiv ℝ f y‖ ≤ M * ω r)
    (hgood : ω (r/32) ≤ ω r / 8)
    (a b : ℝ) (hab : |b-a| ≤ 1/32) :
    |deriv (f ∘ point x r) b - deriv (f ∘ point x r) a| ≤ M * ω r * r / 4 := by
  have hdist : dist (point x r b) (point x r a) ≤ r/32 :=
    (chord x hr a b).trans (by
      simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hab hr.le)
  have hl : r/32 ≤ 1 := by linarith
  have hD := h.derivatives (hi (point_mem x hr.le b)) (hi (point_mem x hr.le a))
    (hdist.trans hl)
  have hD' := hD.trans (mul_le_mul_of_nonneg_left
    ((hw.mono ⟨dist_nonneg,hdist.trans hl⟩ ⟨by positivity,hl⟩ hdist).trans hgood) hM.le)
  have hV : ‖vel x r b - vel x r a‖ ≤ r/32 := by
    rwa [vel,vel,← sub_mul,sub_sub_sub_cancel_right,norm_mul,Complex.norm_I,mul_one,
      ← dist_eq_norm]
  let F := fderiv ℝ f (point x r b)
  let G := fderiv ℝ f (point x r a)
  have h1 : ‖(F-G) (vel x r b)‖ ≤ M * (ω r / 8) * r :=
    ((F-G).le_opNorm _).trans (by
      rw [vel_norm x hr]
      exact mul_le_mul_of_nonneg_right hD' hr.le)
  have h2 : ‖G (vel x r b - vel x r a)‖ ≤ M * ω r * (r/32) :=
    (G.le_opNorm _).trans (mul_le_mul (hb _ (point_mem x hr.le a)) hV
      (norm_nonneg _) (mul_nonneg hM.le (hw.pos hr hr').le))
  have h12 := norm_add_le_of_le h1 h2
  rw [ContinuousLinearMap.sub_apply,map_sub,sub_add_sub_cancel,Real.norm_eq_abs] at h12
  rw [(circle_deriv h.c1 hr hi b).deriv,(circle_deriv h.c1 hr hi a).deriv]
  apply h12.trans
  linarith [mul_pos (mul_pos hM (hw.pos hr hr')) hr]

theorem rescale (hw : Modulus ω) (hr : 0 < r) (hr' : r ≤ 1) :
    ω r / 32 ≤ ω (r/32) := by
  have hc := hw.concave.2 (left_mem_Icc.mpr zero_le_one) (show r ∈ Icc (0:ℝ) 1 from
    ⟨hr.le,hr'⟩) (show (0:ℝ) ≤ 31/32 by norm_num) (show (0:ℝ) ≤ 1/32 by norm_num)
      (by norm_num)
  simp only [smul_eq_mul,hw.zero,mul_zero,zero_add,← mul_div_right_comm,one_mul] at hc
  simpa only [div_mul_eq_mul_div,one_mul] using hc

theorem slice_estimate (h : Budget ω M f) (hw : Modulus ω) (hM : 0 < M)
    (hx : x ∈ inside) (hz : fderiv ℝ f x = 0) (hs : Sides f P x s r)
    (hr : 0 < r) (hr' : r ≤ 1) (hi : sphere x r ⊆ inside) (he : 0 < ε)
    (hε : 256 * ε ≤ M * ω r * r) :
    ENNReal.ofReal (2*ε) * ENNReal.ofReal (4 / (32 * M * ω (r/32))) ≤
      slice f x s ε r := by
  let d := ε / (M * ω r * r)
  have hp := hw.pos hr hr'
  have hp' := hw.pos (show 0 < r/32 by positivity) (by linarith)
  have hC := mul_pos hM hp
  have hd : 0 < d := div_pos he (mul_pos hC hr)
  have hde : M * ω r * r * d = ε := mul_div_cancel₀ _ (mul_pos hC hr).ne'
  have hd' : d ≤ 1/256 := by
    rw [show d = ε / (M * ω r * r) from rfl,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb := h.on_circle hx hz hi hr'
  by_cases hgood : ω (r/32) ≤ ω r / 8
  · apply le_trans _ (fourfold hs h.cont h.c1 hr hi hC hd
      (by linarith [Real.two_le_pi]) hde hb (fun a b hab =>
        variation h hw hM hr hr' hi hb hgood a b (by linarith)))
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hr.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 2*ε * (4 / (M * ω r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_left (by norm_num) hC
        linarith [mul_le_mul_of_nonneg_left (rescale hw hr hr') hM.le]
      _ = r * (8*d) := by
        unfold d
        field_simp
        ring
  · apply le_trans _ (polar_slice h.c1 hr hi hC he hb (level_exists hs h.cont hr hi))
    refine mul_le_mul_of_nonneg_left ?_ (zero_le _)
    apply ENNReal.ofReal_le_ofReal
    have hcomp : 4 / (32 * M * ω (r/32)) ≤ 1 / (M * ω r) := by
      rw [div_le_div_iff₀ (by positivity) hC]
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hgood) hM.le]
    refine hcomp.trans (le_min ?_ le_rfl)
    · rw [div_le_div_iff₀ hC he]
      linarith [mul_le_mul_of_nonneg_right Real.two_le_pi (mul_pos hC hr).le]

end Water
