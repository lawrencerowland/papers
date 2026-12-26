import Water.Hills

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
namespace Model
open MountainPasses

/-! Fubini in the eight ordered, signed triangles about the saddle.
We keep the exact coefficient for the part outside the inner square. -/

variable {ω : ℝ → ℝ} {a b x y ρ ε : ℝ}

theorem swap_volume {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume (Prod.swap ⁻¹' S) = volume S := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.measure_preimage hS.nullMeasurableSet

theorem abs_integral (g : ℝ → ℝ≥0∞) (ha : 0 < a) (b : ℝ) :
    (∫⁻ x in (fun x : ℝ => |x|) ⁻¹' Ioc a b, g |x|) ≤
      2 * ∫⁻ x in Ioo a b, g x := by
  let S := Ioc a b
  let T := (fun x : ℝ => -x) ⁻¹' S
  have hs : MeasurableSet S := measurableSet_Ioc
  have ht : MeasurableSet T := hs.preimage measurable_neg
  have hu : (fun x : ℝ => |x|) ⁻¹' S ⊆ S ∪ T := by
    intro x hx
    change |x| ∈ S at hx
    rcases le_total 0 x with hh|hh
    · left
      rwa [abs_of_nonneg hh] at hx
    · right
      rwa [abs_of_nonpos hh] at hx
  have hi : (∫⁻ x in S, g |x|) = ∫⁻ x in Ioo a b, g x := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun hs (fun _ hx => congrArg g (abs_of_pos (ha.trans hx.1)))
  have hj : (∫⁻ x in T, g |x|) = ∫⁻ x in S, g |x| := by
    rw [← lintegral_indicator ht, ← lintegral_indicator hs, ← lintegral_neg_eq_self
      (μ := volume) (S.indicator (fun x : ℝ => g |x|))]
    apply lintegral_congr
    intro x
    by_cases hx : -x ∈ S
    · rw [indicator_of_mem (show x ∈ T from hx),indicator_of_mem hx,abs_neg]
    · rw [indicator_of_notMem (show x ∉ T from hx),indicator_of_notMem hx]
  refine (lintegral_mono_set hu).trans ((lintegral_union_le _ S T).trans ?_)
  rw [hj,hi,two_mul]

theorem slice_bound {S : Set (ℝ × ℝ)} {T : Set ℝ}
    (hm : MeasurableSet S) (ht : MeasurableSet T) (hs : ∀ p ∈ S, p.1 ∈ T)
    (g : ℝ → ℝ≥0∞) (hg : ∀ x ∈ T, volume (Prod.mk x ⁻¹' S) ≤ g x) :
    volume S ≤ ∫⁻ x in T, g x := by
  rw [Measure.volume_eq_prod,Measure.prod_apply hm,← lintegral_indicator ht]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx]
    exact hg x hx
  have hv : Prod.mk x ⁻¹' S = ∅ :=
    eq_empty_of_forall_notMem (fun _ hy => hx (hs _ hy))
  dsimp only
  rw [hv,measure_empty]
  exact zero_le _

theorem two_intervals {S : Set ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ y ∈ S, a ≤ |y| ∧ |y|-a ≤ d) :
    volume S ≤ ENNReal.ofReal (2*d) := by
  have hu : S ⊆ Icc a (a+d) ∪ Icc (-(a+d)) (-a) := by
    intro y hy
    obtain ⟨h1,h2⟩ := hs _ hy
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h] at h1 h2
      exact Or.inl ⟨h1,by linarith⟩
    rw [abs_of_nonpos h] at h1 h2
    exact Or.inr ⟨by linarith,by linarith⟩
  refine (measure_mono hu).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

def strip (ω : ℝ → ℝ) (ρ ε : ℝ) := {p : ℝ × ℝ |
  |p.1| ∈ Ioc (ρ/4) (1/4) ∧ |p.1| ≤ |p.2| ∧ |p.2| ≤ 1/4 ∧ Y ω p.2 - Y ω p.1 ≤ ε}

variable (h : Modulus ω)
include h

theorem strip_meas : MeasurableSet (strip ω ρ ε) :=
  (measurableSet_Ioc.preimage continuous_fst.abs.measurable).inter
    ((isClosed_le continuous_fst.abs continuous_snd.abs).measurableSet.inter
      ((isClosed_le continuous_snd.abs continuous_const).measurableSet.inter
        (isClosed_le (((Y_c1 h).continuous.comp continuous_snd).sub
          ((Y_c1 h).continuous.comp continuous_fst)) continuous_const).measurableSet))

theorem strip_slice (hρ : 0 < ρ) (he : 0 < ε) (hx : |x| ∈ Ioc (ρ/4) (1/4)) :
    volume (Prod.mk x ⁻¹' strip ω ρ ε) ≤ ENNReal.ofReal (8*ε) * reciprocal ω (4* |x|) := by
  have hp := h.pos (show 0 < 4* |x| by linarith [hx.1]) (by linarith [hx.2])
  rw [reciprocal,← ENNReal.ofReal_mul (by positivity),
    show 8*ε*(1/ω (4* |x|)) = 2*(4*ε/ω (4* |x|)) by ring]
  apply two_intervals (a := |x|) (by positivity)
  intro y hy
  change (x,y) ∈ strip ω ρ ε at hy
  obtain ⟨_,hxy,hy,hb⟩ := hy
  dsimp only at hxy hy hb
  refine ⟨hxy,(le_div_iff₀ hp).mpr ?_⟩
  rw [← Y_abs ω y,← Y_abs ω x,Y_form h ⟨abs_nonneg y,hy⟩,
    Y_form h ⟨abs_nonneg x,hx.2⟩] at hb
  have hl := h.increment (show 0 ≤ 4* |x| by positivity)
    (show 4* |x| ≤ 4* |y| by linarith) (by linarith)
  linarith

theorem strip_integral (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    (∫⁻ x in Ioo (ρ/4) (1/4), reciprocal ω (4*x)) =
      ENNReal.ofReal (J ω ρ/4) := by
  have hp (x : ℝ) (hx : x ∈ Ioo (ρ/4) (1/4)) : 4*x ∈ Icc ρ 1 :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hpos (x : ℝ) (hx : x ∈ Ioo (ρ/4) (1/4)) :=
    h.pos (hρ.trans_le (hp x hx).1) (hp x hx).2
  have hfin : (∫⁻ x in Ioo (ρ/4) (1/4), reciprocal ω (4*x)) ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _ in Ioo (ρ/4) (1/4), ENNReal.ofReal (1/ρ) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro x hx
        have hm := hp x hx
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hρ
          (hm.1.trans (h.id_le ⟨hρ.le.trans hm.1,hm.2⟩)))
      _ < ⊤ := by
        rw [setLIntegral_const,Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hc : ContinuousOn (fun x => 1/ω (4*x)) (Ioo (ρ/4) (1/4)) := by
    refine continuousOn_const.div (h.continuous.comp
      (continuousOn_const.mul continuousOn_id) ?_) (fun x hx => (hpos x hx).ne')
    exact fun x hx => ⟨hρ.le.trans (hp x hx).1,(hp x hx).2⟩
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  unfold reciprocal
  rw [← interval_eq_lower (by linarith) hc (fun x hx =>
    div_nonneg zero_le_one (hpos x hx).le),intervalIntegral.integral_comp_mul_left
      (fun x => 1/ω x) (by norm_num : (4:ℝ) ≠ 0),smul_eq_mul,
      mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  unfold J
  ring

theorem strip_volume (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : 0 < ε) :
    volume (strip ω ρ ε) ≤ ENNReal.ofReal (4*ε*J ω ρ) := by
  let T := (fun x : ℝ => |x|) ⁻¹' Ioc (ρ/4) (1/4)
  have ht : MeasurableSet T := measurableSet_Ioc.preimage continuous_id.abs.measurable
  apply le_trans (slice_bound (strip_meas h) ht (fun p hp => hp.1)
    (fun x => ENNReal.ofReal (8*ε) * reciprocal ω (4* |x|)) (fun _ hx => strip_slice h hρ he hx))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_integral
    (fun x => reciprocal ω (4*x)) (show 0 < ρ/4 by positivity) (1/4)) (zero_le _))
  rw [strip_integral h hρ hρ',← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Model
end Water
