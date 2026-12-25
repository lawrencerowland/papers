import MountainPasses.Ridge.Weights.ReadBox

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

theorem radial_test (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : ℂ, g (‖z‖^2)) = ENNReal.ofReal π * ∫⁻ s in Ioi (0:ℝ), g s := by
  have he := polar_sq (fun z : ℂ => g (‖z‖^2)) (hg.comp (continuous_norm.pow 2).measurable)
  have hm (u : ℝ) : (∫⁻ s in Ioi (0:ℝ), g (‖point 0 (√s) u‖^2)) =
      ∫⁻ s in Ioi (0:ℝ), g s := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [point_polar,zero_add,Complex.norm_polarCoord_symm,sq_abs,Real.sq_sqrt (le_of_lt hs)]
  simp only [hm,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo] at he
  apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [he,show π - -π = 2*π by ring,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  rw [mul_comm _ ((2:ℝ≥0∞)*_),mul_assoc]

theorem subtract_scale (h : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Iic h, g t) =
      ENNReal.ofReal base * ∫⁻ s in Ioi (0:ℝ), g (h-base*s) := by
  let l := fun s => h-base*s
  have he : l '' Ioi (0:ℝ) = Iio h := by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact sub_lt_self _ (mul_pos base_pos hs)
    intro ht
    exact ⟨(h-t)/base,div_pos (sub_pos.mpr ht) base_pos,by
      rw [show l ((h-t)/base) = h-base*((h-t)/base) from rfl,mul_div_cancel₀ _ base_pos.ne',
        sub_sub_cancel]⟩
  have hi : InjOn l (Ioi 0) := by
    intro a _ b _ hh
    exact mul_left_cancel₀ base_pos.ne' (sub_right_injective hh)
  have hd (s : ℝ) : HasDerivAt l (-base) s := by
    simpa [l] using (((hasDerivAt_id' s).const_mul base).const_sub h)
  rw [← Measure.restrict_congr_set Iio_ae_eq_Iic,← he,
    lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => -base) measurableSet_Ioi
      (fun x _ => (hd x).hasDerivWithinAt) hi,abs_neg,abs_of_pos base_pos,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem quadratic_test (z₀ : ℂ) (h : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : ℂ, g (h-base*‖z-z₀‖^2)) =
      ENNReal.ofReal (π/base) * ∫⁻ t in Iic h, g t := by
  let l := fun r => g (h-base*r)
  have hl : Measurable l := hg.comp (measurable_const.sub (measurable_const.mul measurable_id))
  change (∫⁻ z : ℂ, l (‖z-z₀‖^2)) = _
  rw [lintegral_sub_right_eq_self (fun z : ℂ => l (‖z‖^2)),radial_test l hl,subtract_scale,
    ← mul_assoc,← ENNReal.ofReal_mul (by have := base_pos;positivity : 0 ≤ π/base),
    div_mul_cancel₀ _ base_pos.ne']

def roof (i : Fin (n+1)) (z : ℂ) := 1-base*‖z-(peak i:ℂ)‖^2

theorem roof_sm (i : Fin (n+1)) : ContDiff ℝ ∞ (roof i) :=
  contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)))

theorem peak_bump (m : Plan w b) (i : Fin (n+1)) :
    ∃ k : ContDiffBump (1:ℝ), ∀ z, k.rOut ≥ dist (roof i z) 1 → z ∈ lane i ∧ m.F z = roof i z := by
  have hi : (peak i:ℂ) ∈ lane i := peak_mem i
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp
    (((lane_open i).eventually_mem hi).and (m.cap_eq i))
  let k := Window.bump 1 (half_pos (mul_pos base_pos (sq_pos_of_pos hr)))
  refine ⟨k,fun z hz => hh ?_⟩
  have hx : dist (roof i z) 1 < base*r^2 :=
    lt_of_le_of_lt hz (half_lt_self (mul_pos base_pos (sq_pos_of_pos hr)))
  rw [Real.dist_eq,roof,sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (mul_nonneg base_pos.le (sq_nonneg _))] at hx
  rw [mem_ball,dist_eq_norm]
  exact lt_of_not_ge (fun h => hx.not_ge (mul_le_mul_of_nonneg_left (by gcongr) base_pos.le))

theorem cap_sample (m : Plan w b) (i : Fin (n+1)) :
    ∃ k : Sample m.F n, 0 < k.wt (peak i) ∧ k.ForLeaf i ∧ 0 < k.den i 1 := by
  obtain ⟨k,hk⟩ := peak_bump m i
  have hf (z) (hz : k (roof i z) ≠ 0) := hk z (le_of_not_ge fun h => hz (k.zero_of_le_dist h))
  let w' := fun z => k (roof i z)
  let d := fun j t => if j = i then (π/base)*k t else 0
  have hp : 0 < π/base := div_pos pi_pos base_pos
  have hD (j) : ContDiff ℝ ∞ (d j) := by
    by_cases hj : j = i
    · simp only [d,if_pos hj];exact contDiff_const.mul k.contDiff
    simp only [d,if_neg hj];exact contDiff_const
  have hn (j t) : 0 ≤ d j t := by
    unfold d
    split
    · exact mul_nonneg hp.le k.nonneg
    exact le_rfl
  have he (j) : Slices m.F (lane j) w' (d j) := by
    by_cases hj : j = i
    · subst j
      intro g hg
      rw [trim (lane_open i).measurableSet (by
        intro z hz
        have ha : w' z = 0 := by_contra (fun hh => hz (hf _ hh).1)
        simp [ha])]
      let l := fun t => ENNReal.ofReal (k t)*g t
      have hh := quadratic_test (peak i) 1 l (k.continuous.measurable.ennreal_ofReal.mul hg)
      simp only [d,if_true,ENNReal.ofReal_mul hp.le,mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine Eq.trans (lintegral_congr ?_) hh
      intro z
      by_cases hz : k (roof i z) = 0
      · change ENNReal.ofReal (k (roof i z))*g _ = l (roof i z)
        simp [l,hz]
      rw [(hf z hz).2]
      rfl
    apply (Slices.zero _ _).congr (lane_open j).measurableSet
    · intro z hz
      exact by_contra (fun h => hj (ridge_unique hz (hf z h).1))
    intro t _
    exact if_neg hj
  let K : Sample m.F n := ⟨w',d,k.contDiff.comp (roof_sm i),fun _ => k.nonneg,hD,hn,he⟩
  have h0 : k 1 = 1 := k.one_of_mem_closedBall (mem_closedBall_self k.rIn_pos.le)
  refine ⟨K,?_,?_,?_⟩
  · change 0 < k (roof i (peak i))
    simp [roof,h0]
  · intro z hz
    have hd : k.rOut < dist (roof i z) 1 := lt_of_not_ge fun h => hz (hk z h).1
    filter_upwards [((roof_sm i).continuous.continuousAt.dist continuousAt_const).eventually
      (lt_mem_nhds hd)] with y hy
    exact k.zero_of_le_dist (le_of_lt hy)
  change 0 < d i 1
  simpa [d,h0] using hp

end MountainPasses.Ridge
