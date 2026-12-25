import MountainPasses.Ridge.Model.Blank

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

theorem spine_mix (b : Fin n → ℝ) (x) :
    deriv (spine b) x = (1-taper (x^2))*(-2*base*x) +
      taper (x^2)*deriv (middle b) x +
      deriv taper (x^2)*(2*x)*(middle b x-bed x) := by
  have hm := ((middle_sm b).differentiable (by simp) x).hasDerivAt
  have ha := taper_d.comp x ((hasDerivAt_id' x).pow 2)
  have hd := (bed_d x).add (ha.mul (hm.sub (bed_d x)))
  have he : spine b = fun x => bed x+taper (x^2)*(middle b x-bed x) := funext (spine_eq _)
  rw [he]
  erw [hd.deriv]
  simp only [Function.comp_apply,Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat, Nat.reduceSub,pow_one]
  ring

theorem spine_exterior (hb : Low b) (hx : 1/16 ≤ |x|) : deriv (spine b) x ≠ 0 := by
  rcases le_or_gt (1/8) |x| with hl|hl
  · rw [(spine_far b hl).deriv_eq,(bed_d x).deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) base_pos.ne') (abs_pos.mp (by linarith))
  have hh := lift_pos hb (show |x| ≤ 1 by linarith)
  have hd := taper_anti.deriv_nonpos (x := x^2)
  rw [spine_mix]
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h] at hx
    have hu : x < loc n 0 := by linarith [(abs_lt.mp (loc_small (Nat.zero_le (2*n)))).1]
    rw [(middle_left b hu).deriv_eq,(cap_d _ _).deriv]
    exact ne_of_gt (add_pos_of_pos_of_nonneg
      (Sector.mix_pos (by unfold base;linarith) (by unfold base;linarith) (taper_range _))
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hd (by linarith)) hh.le))
  rw [abs_of_nonneg h] at hx
  have hu : loc n (2*n) < x := by linarith [(abs_lt.mp (loc_small (n := n) le_rfl)).2]
  rw [(middle_right b hu).deriv_eq,(cap_d _ _).deriv]
  have hn := Sector.mix_pos (show 0 < -(-2*base*x) by unfold base;linarith)
    (show 0 < -(-2*base*(x-loc n (2*n))) by unfold base;linarith) (taper_range (x^2))
  have hi := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd (show 0 ≤ 2*x by linarith)) hh.le
  exact ne_of_lt (by linarith only [hn,hi])

theorem spine_crit (hb : Low b) (h : deriv (spine b) x = 0) :
    (∃ i : Fin (n+1), x = peak i) ∨ (∃ j : Fin n, x = gap j) := by
  have hx : |x| < 1/16 := lt_of_not_ge fun he => spine_exterior hb he h
  rw [(spine_near b hx).deriv_eq] at h
  have hl : loc n 0 ≤ x := by
    by_contra! ht
    rw [(middle_left b ht).deriv_eq,(cap_d _ _).deriv,base] at h
    linarith
  have hu : x ≤ loc n (2*n) := by
    by_contra! ht
    rw [(middle_right b ht).deriv_eq,(cap_d _ _).deriv,base] at h
    linarith
  rcases between_or_loc n _ hl hu with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · by_cases ht : k%2 = 0
    · exact .inl ⟨⟨k/2,by omega⟩,by rw [he,peak];simp only;congr 1; omega⟩
    exact .inr ⟨⟨k/2,by omega⟩,by rw [he,gap];simp only;congr 1; omega⟩
  exact False.elim (middle_deriv_ne hb hk he h)

theorem spine_peak (b : Fin n → ℝ) (i : Fin (n+1)) : spine b (peak i) = 1 := by
  rw [spine,(blank_peak b i).eq_of_nhds];simp

theorem spine_gap (b : Fin n → ℝ) (j : Fin n) : spine b (gap j) = b j := by
  rw [spine,(blank_gap b j).eq_of_nhds];simp [Sector.quad]

theorem spine_le (hb : Low b) (x) : spine b x ≤ 1 := by
  have hd (t) (ht : 1 ≤ |t|) : spine b t ≤ 1 := by
    rw [(spine_far b (show 1/8 ≤ |t| by linarith)).eq_of_nhds,bed,base]
    linarith [sq_nonneg t]
  rcases le_or_gt 1 |x| with h|h
  · exact hd x h
  obtain ⟨y,hy,he⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1:ℝ) 1).Nonempty from ⟨x,abs_le.mp h.le⟩) (spine_sm b).continuous.continuousOn
  refine (show spine b x ≤ spine b y from he (abs_le.mp h.le)).trans ?_
  rcases le_or_gt 1 |y| with hh|hh
  · exact hd y hh
  have hm : IsLocalMax (spine b) y := he.isLocalMax (Icc_mem_nhds (abs_lt.mp hh).1 (abs_lt.mp hh).2)
  rcases spine_crit hb hm.deriv_eq_zero with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact (spine_peak _ _).le
  rw [spine_gap]
  linarith [(hb j).2]

theorem blank_le (hb : Low b) (z) : blank b z ≤ 1 :=
  (blank_le_spine hb z).trans (spine_le hb _)

/-- A horizontal interval cannot dip below its endpoints without reaching
a gap. This includes the case where a gap is exactly at the threshold. -/
theorem spine_interval (hb : Low b) {t : ℝ} (ht : t ≤ 1)
    (hx : t ≤ spine b x) (hy : t ≤ spine b y)
    (h : ∀ j : Fin n, gap j ∈ uIcc x y → t ≤ b j) :
    ∀ z ∈ uIcc x y, t ≤ spine b z := by
  obtain ⟨p,hp,hm⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
    (spine_sm b).continuous.continuousOn
  intro z hz
  refine le_trans ?_ (show spine b p ≤ spine b z from hm hz)
  rcases hp.1.eq_or_lt with he|hl
  · rw [← he,min_def]; split <;> assumption
  rcases hp.2.eq_or_lt with he|hu
  · rw [he,max_def]; split <;> assumption
  have hi : IsLocalMin (spine b) p := hm.isLocalMin (Icc_mem_nhds hl hu)
  rcases spine_crit hb hi.deriv_eq_zero with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · rwa [spine_peak]
  rw [spine_gap];exact h j hp

end MountainPasses.Ridge
