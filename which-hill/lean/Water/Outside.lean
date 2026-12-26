import Water.Strip

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
namespace Model
open MountainPasses

/-! The two parts away from the saddle and the inner square. -/

variable {ω : ℝ → ℝ} {a b x y ρ ε : ℝ}

def far (g k : ℝ → ℝ) (r ε : ℝ) := {p : ℝ × ℝ |
  |p.1| ≤ 1 ∧ r ≤ |p.2| ∧ |g p.1 - k p.2| ≤ ε}

theorem far_meas {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k) {r : ℝ} :
    MeasurableSet (far g k r ε) :=
  (isClosed_le continuous_fst.abs continuous_const).measurableSet.inter
    ((isClosed_le continuous_const continuous_snd.abs).measurableSet.inter
      (isClosed_le (((hg.comp continuous_fst).sub (hk.comp continuous_snd)).abs)
        continuous_const).measurableSet)

theorem far_volume {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k) {r L : ℝ}
    (hl : 0 < L) (he : 0 < ε)
    (hwidth : ∀ x y : ℝ, r ≤ |x| → |x| ≤ |y| → |y| - |x| ≤ L* |k x - k y|) :
    volume (far g k r ε) ≤ ENNReal.ofReal (16*L*ε) := by
  apply le_trans (slice_bound (far_meas hg hk) (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
    (fun _ hp => abs_le.mp hp.1) (fun _ => ENNReal.ofReal (4*(L*(2*ε)))) ?_)
  · rw [setLIntegral_const,Real.volume_Icc,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro u _
  apply Twin.volume_width (by positivity)
  intro x hx y hy hxy
  have hx' : (u,x) ∈ far g k r ε := hx
  have hy' : (u,y) ∈ far g k r ε := hy
  have h1 : |g u - k x| ≤ ε := hx'.2.2
  have h2 : |g u - k y| ≤ ε := hy'.2.2
  refine (hwidth x y hx'.2.1 hxy).trans (mul_le_mul_of_nonneg_left ?_ hl.le)
  rw [abs_le] at *
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

def box (ε : ℝ) :=
  Icc (-(2*Real.sqrt ε)) (2*Real.sqrt ε) ×ˢ Icc (-(2*Real.sqrt ε)) (2*Real.sqrt ε)

theorem box_volume (he : 0 < ε) : volume (box ε) = ENNReal.ofReal (16*ε) := by
  rw [box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [Real.sqrt_pos.mpr he])]
  congr 1
  nlinarith [Real.sq_sqrt he.le]

variable (h : Modulus ω)
include h

theorem far_Y (he : 0 < ε) :
    volume (far (X ω) (Y ω) (1/16) ε) ≤ ENNReal.ofReal (256*ε) := by
  rw [show 256*ε = 16*16*ε by ring]
  apply far_volume (X_c1 h).continuous (Y_c1 h).continuous (by norm_num) he
  intro x y hx hxy
  rw [← Y_abs ω x,← Y_abs ω y]
  have h1 : (|y| - |x|)/16 ≤ Y ω |y| - Y ω |x| := by
    rcases le_total (1/8) |x| with h' | h'
    · linarith [Y_increment_far h h' hxy]
    exact le_trans (by nlinarith) (Y_increment h (abs_nonneg x) hxy (by linarith))
  linarith [neg_le_abs (Y ω |x| - Y ω |y|)]

theorem far_X (he : 0 < ε) :
    volume (far (Y ω) (X ω) (3/8) ε) ≤ ENNReal.ofReal (128*ε) := by
  rw [show 128*ε = 16*8*ε by ring]
  apply far_volume (Y_c1 h).continuous (X_c1 h).continuous (by norm_num) he
  intro x y hx hxy
  rw [← X_abs ω x,← X_abs ω y,X_side h (by linarith),X_side h (by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hl := Y_increment_far h (show 1/8 ≤ |x|-1/4 by linarith)
    (show |x|-1/4 ≤ |y|-1/4 by linarith)
  linarith

theorem plateau_gap (hx : 1/8 ≤ |x|) (hx' : |x| ≤ 3/8) (hy : |y| ≤ 1/16) :
    1/256 ≤ X ω x - Y ω y := by
  rw [← X_abs ω x,← Y_abs ω y,X_side h hx,← Y_abs ω (|x|-1/4)]
  have h1 := (Y_strict h).monotoneOn
    (show |(|x|-1/4)| ∈ Ici (0:ℝ) from abs_nonneg (|x|-1/4))
    (show (1/8:ℝ) ∈ Ici 0 by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h2 := (Y_strict h).monotoneOn
    (show |y| ∈ Ici (0:ℝ) from abs_nonneg y) (show (1/16:ℝ) ∈ Ici 0 by norm_num) hy
  have h3 := Y_increment h (by norm_num) (show (1:ℝ)/16 ≤ 1/8 by norm_num) (by norm_num)
  linarith

theorem central_box (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : primitive ω ρ = ε)
    (hx : |x| ≤ ρ/4) (hy : |y| ≤ 1/4) (hb : Y ω y - Y ω x ≤ ε) :
    (x,y) ∈ box ε := by
  have h0 := (h.primitive_pos hρ hρ').trans_eq he
  have hh : Y ω x ≤ ε/16 := by
    rw [← Y_abs ω x,Y_form h ⟨abs_nonneg x,by linarith⟩]
    exact div_le_div_of_nonneg_right ((h.primitive_strict.monotoneOn
      ⟨by positivity,by linarith⟩ ⟨hρ.le,hρ'⟩ (by linarith)).trans_eq he) (by norm_num)
  have hs (v : ℝ) (hv : |v| ≤ 1/4) (h' : Y ω v ≤ ε + ε/16) :
      v ∈ Icc (-(2*Real.sqrt ε)) (2*Real.sqrt ε) := by
    rw [← Y_abs ω v,Y_form h ⟨abs_nonneg v,hv⟩] at h'
    have hsq := h.primitive_sq (show 4* |v| ∈ Icc (0:ℝ) 1 from ⟨by positivity,by linarith⟩)
    exact abs_le.mp (le_of_sq_le_sq (by nlinarith [Real.sq_sqrt h0.le]) (by positivity))
  exact ⟨hs x (by linarith) (by linarith),hs y hy (by linarith)⟩

theorem cover (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : primitive ω ρ = ε) (he' : ε ≤ 1/256) :
    band (terrain ω) 0 ε ⊆ Complex.measurableEquivRealProd ⁻¹'
      ((box ε ∪ (strip ω ρ ε ∪ Prod.swap ⁻¹' strip ω ρ ε)) ∪
        (far (X ω) (Y ω) (1/16) ε ∪ Prod.swap ⁻¹' far (Y ω) (X ω) (3/8) ε)) := by
  intro z hz
  obtain ⟨hx,hy⟩ := Twin.coords hz.1
  have hh : |X ω z.re - Y ω z.im| < ε := by
    have hl : dist (terrain ω z) 0 < ε := hz.2
    simpa [terrain,Real.dist_eq] using hl
  rcases le_total (1/16) |z.im| with hiy|hiy
  · exact Or.inr (Or.inl ⟨hx,hiy,hh.le⟩)
  rcases le_total (3/8) |z.re| with hi|hi
  · rw [abs_sub_comm] at hh
    exact Or.inr (Or.inr ⟨hy,hi,hh.le⟩)
  have hlo : |z.re| ≤ 1/8 := le_of_not_gt (fun ht =>
    (hh.trans_le he').not_ge ((plateau_gap h ht.le hi hiy).trans (le_abs_self _)))
  rw [X_central h hlo] at hh
  left
  rcases le_total |z.re| |z.im| with hxy|hyx
  · have hb : Y ω z.im - Y ω z.re ≤ ε := by rw [abs_sub_comm] at hh; exact (le_abs_self _).trans hh.le
    rcases lt_or_ge (ρ/4) |z.re| with ht|ht
    · exact Or.inr (Or.inl ⟨⟨ht,by change |z.re| ≤ 1/4; linarith⟩,hxy,
        by change |z.im| ≤ 1/4; linarith,hb⟩)
    exact Or.inl (central_box h hρ hρ' he ht (by linarith) hb)
  have hb := (le_abs_self _).trans hh.le
  rcases lt_or_ge (ρ/4) |z.im| with ht|ht
  · exact Or.inr (Or.inr ⟨⟨ht,by change |z.im| ≤ 1/4; linarith⟩,hyx,
      by change |z.re| ≤ 1/4; linarith,hb⟩)
  have hb' := central_box h hρ hρ' he ht (by linarith) hb
  exact Or.inl ⟨hb'.2,hb'.1⟩

end Model
end Water
