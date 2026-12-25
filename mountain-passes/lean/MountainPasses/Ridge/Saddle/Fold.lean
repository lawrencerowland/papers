import MountainPasses.Ridge.Saddle.Clipped

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

theorem adjacent {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo a c, g t) = (∫⁻ t in Ioo a b, g t) + (∫⁻ t in Ioo b c, g t) := by
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    Ioc_union_Ioc_eq_Ioc hab hbc]

theorem mirror (a b c : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (c-b) (c-a), g t) = ∫⁻ t in Ioo a b, g (c-t) := by
  have hi : (fun t => c-t) '' Ioo a b = Ioo (c-b) (c-a) := by
    ext t
    constructor
    · rintro ⟨u,⟨h1,h2⟩,rfl⟩
      exact ⟨by linarith,by linarith⟩
    rintro ⟨h1,h2⟩
    exact ⟨c-t,⟨by linarith,by linarith⟩,by ring⟩
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo a b)
    (f := fun t => c-t) (f' := fun _ => -1) measurableSet_Ioo
    (fun t _ => ((hasDerivAt_id' t).const_sub c).hasDerivWithinAt)
    (fun _ _ _ _ eq => sub_right_inj.mp eq) g
  simpa only [hi,abs_neg,abs_one,ENNReal.ofReal_one,one_mul] using he

theorem fold_quarter (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (-π) π, g (cos (2*t))) = 4*(∫⁻ t in Ioo (0:ℝ) (π/2), g (cos (2*t))) := by
  let G := fun t => g (cos (2*t))
  have h1 := mirror 0 π 0 G
  simp only [G,zero_sub,mul_neg,cos_neg,neg_zero] at h1
  have h2 := mirror 0 (π/2) π G
  have he : ∀ t, G (π-t) = G t := fun t => by
    unfold G
    rw [mul_sub,cos_two_pi_sub]
  simp_rw [sub_zero,show π-π/2=π/2 by ring,he] at h2
  unfold G at h2
  rw [adjacent (neg_nonpos.mpr pi_pos.le) pi_pos.le,h1,
    adjacent (half_pos pi_pos).le (half_le_self pi_pos.le),h2]
  ring

theorem angle_int (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (0:ℝ) (π/2), g (turn (cos (2*t)))) =
      ENNReal.ofReal (π/36) * ∫⁻ v in Ioo (0:ℝ) 18, g v := by
  let k := π/36
  have hp : 0 < k := by unfold k; positivity
  have he : k*18 = π/2 := by unfold k;ring
  have hi : (fun t => k*t) '' Ioo 0 18 = Ioo 0 (π/2) := by
    ext y
    constructor
    · rintro ⟨x,⟨hl,hu⟩,rfl⟩
      exact ⟨mul_pos hp hl,(mul_lt_mul_of_pos_left hu hp).trans_eq he⟩
    rintro ⟨hl,hu⟩
    exact ⟨y/k,⟨div_pos hl hp,(div_lt_iff₀ hp).mpr (by linarith)⟩,mul_div_cancel₀ _ hp.ne'⟩
  have hs := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 18)
    (f := fun t => k*t) (f' := fun _ => k) measurableSet_Ioo
    (fun t _ => (by simpa using ((hasDerivAt_id' t).const_mul k) :
      HasDerivAt (fun x => k*x) k t).hasDerivWithinAt)
    (fun _ _ _ _ eq => mul_left_cancel₀ hp.ne' eq) (fun t => g (turn (cos (2*t))))
  rw [hi] at hs
  rw [hs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro v hv
  obtain ⟨hl,hu⟩ := hv
  have hb : 2*(k*v) ≤ π := by linarith [mul_lt_mul_of_pos_left hu hp]
  dsimp only
  rw [abs_of_pos hp,turn,arccos_cos (by positivity) hb,
    show 2*(k*v)*18 / π = v by unfold k; field_simp; ring]

theorem fold (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ≥0∞)
    (hW : Measurable (fun v => ∫⁻ s in Ioi (0:ℝ), g s (wave f v s)))
    (hg : Measurable (fun z : ℂ => g (‖z‖^2) (S f z))) :
    (∫⁻ z : ℂ, g (‖z‖^2) (S f z)) =
      ENNReal.ofReal (π/18) * ∫⁻ v in Ioo (0:ℝ) 9,
        (∫⁻ s in Ioi (0:ℝ), g s (Y f v s)) +
        ∫⁻ s in Ioi (0:ℝ), g s (-Y f v s) := by
  let W := fun v => ∫⁻ s in Ioi (0:ℝ), g s (wave f v s)
  have he : 2 * (∫⁻ z : ℂ, g (‖z‖^2) (S f z)) =
      ∫⁻ t in Ioo (-π) π, W (turn (cos (2*t))) := by
    rw [polar_sq _ hg]
    apply lintegral_congr
    intro t
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hp : 0 < s := hs
    have hz : point 0 (√s) t ≠ 0 := by
      intro hh
      have h := point_sq hp.le t
      rw [hh,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
      exact hp.ne h
    dsimp only
    rw [S,if_neg hz,point_sq hp.le,direction_point (sqrt_pos.mpr hp).ne',level]
  have ht := fold_quarter (fun d => W (turn d))
  rw [ht,angle_int W] at he
  have hd := mirror 0 9 18 W
  rw [show (18:ℝ)-9=9 by norm_num,sub_zero] at hd
  have hw : (∫⁻ v in Ioo (0:ℝ) 18, W v) = ∫⁻ v in Ioo (0:ℝ) 9,
      (∫⁻ s in Ioi (0:ℝ), g s (Y f v s)) + ∫⁻ s in Ioi (0:ℝ), g s (-Y f v s) := by
    rw [adjacent (b := 9) (by norm_num) (by norm_num),hd]
    have hl : Measurable W := hW
    rw [← lintegral_add_left hl]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro v hv
    dsimp only [W]
    simp_rw [wave_neg]
    simp only [wave,if_pos hv.2]
  rw [hw] at he
  apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [he,← mul_assoc,← mul_assoc,
    show (4:ℝ≥0∞)*ENNReal.ofReal (π/36) = 2*ENNReal.ofReal (π/18) from by
      rw [← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
      congr 1;ring]

end MountainPasses.Ridge.Sector
