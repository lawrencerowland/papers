import MountainPasses.Ridge.Saddle.Flood

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

def coeff (f : ℝ → ℝ) (R : ℝ) := π/18 * (16 * J f R)
def localLaw (f : ℝ → ℝ) (R : ℝ) :=
  (volume.restrict (closedBall (0:ℂ) R)).map (S f)

variable (g : FiniteScale f) {R : ℝ}
include g

theorem coeff_pos (hR : 0 < R) : 0 < coeff f R := by
  have hp := pos_of_mul_pos_right ((sq_pos_of_pos hR).trans_le (g.J_lower hR)) (g.pos hR).le
  unfold coeff
  positivity

theorem integrated (hh : 0 < h) (hR : 0 < R) (he : h ≤ f R) :
    (∫⁻ v in Ioo (0:ℝ) 9, ENNReal.ofReal (filled f h R v)) =
      ENNReal.ofReal (16*h*J f R) := by
  have hc := filled_cont g hh hR
  have hint := hc.integrableOn_Icc (a := 0) (b := 9) (μ := volume)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      (hint.mono_set Ioc_subset_Icc_self) (Eventually.of_forall (fun x => (filled_pos g hh hR x).le)),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 9),filled_integral g hh hR he]

theorem law_formula (hR : 0 < R) {D : Set ℝ} (hD : MeasurableSet D)
    (G : ℝ → ℝ → ℝ≥0∞)
    (hG : ∀ s y, G s y = (Iic (R^2)).indicator (fun _ => D.indicator (1 : ℝ → ℝ≥0∞) y) s) :
    localLaw f R D = ENNReal.ofReal (π/18) * ∫⁻ v in Ioo (0:ℝ) 9,
      (∫⁻ s in Ioi (0:ℝ), G s (Y f v s)) +
        ∫⁻ s in Ioi (0:ℝ), G s (-Y f v s) := by
  have hm : Measurable (Function.uncurry G) := by
    rw [show G = fun s y => (Iic (R^2)).indicator (fun _ => D.indicator (1 : ℝ → ℝ≥0∞) y) s from
      funext fun s => funext (hG s)]
    exact ((measurable_const.indicator hD).comp measurable_snd).indicator
      (measurableSet_Iic.preimage measurable_fst)
  have hh : Measurable (fun z : ℂ => G (‖z‖^2) (S f z)) :=
    hm.comp ((measurable_id.norm.pow_const 2).prodMk (S_cont g).measurable)
  rw [← fold f G (measurable_rays g G hm) hh,localLaw,
    Measure.map_apply (S_cont g).measurable hD,
    Measure.restrict_apply ((S_cont g).measurable hD),
    ← lintegral_indicator_one (((S_cont g).measurable hD).inter measurableSet_closedBall)]
  apply lintegral_congr
  intro z
  have he : z ∈ closedBall 0 R ↔ ‖z‖^2 ≤ R^2 := by
    rw [mem_closedBall,dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg z) hR.le).symm
  by_cases h1 : S f z ∈ D <;> by_cases h2 : ‖z‖^2 ≤ R^2 <;>
    simp [hG,indicator,he,h1,h2]

theorem local_pos (hh : 0 < h) (hR : 0 < R) (he : h ≤ f R)
    (hb : 5/4*B f h ≤ R^2) :
    localLaw f R (Ioc 0 h) = ENNReal.ofReal (coeff f R*h) := by
  rw [law_formula g hR measurableSet_Ioc (slab R h) (fun _ _ => rfl)]
  have ht : ENNReal.ofReal (coeff f R*h) =
      ENNReal.ofReal (π/18) * ENNReal.ofReal (16*h*J f R) := by
    rw [← ENNReal.ofReal_mul (by positivity),coeff];congr 1; ring
  rw [ht,← integrated g hh hR he]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro v hv
  dsimp only
  rw [ray_mass g hh hR he hb hv.2,ray_empty g _ _ hv.2,add_zero]

theorem local_neg (hh : 0 < h) (hR : 0 < R) (he : h ≤ f R)
    (hb : 5/4*B f h ≤ R^2) :
    localLaw f R (Ico (-h) 0) = ENNReal.ofReal (coeff f R*h) := by
  have ht (s y : ℝ) :
      slab R h s (-y) = (Iic (R^2)).indicator (fun _ =>
        (Ico (-h) 0).indicator (1 : ℝ → ℝ≥0∞) y) s := by
    simp only [slab,indicator,mem_Ico,mem_Ioc,neg_le,neg_pos, and_comm,Pi.one_apply]
  rw [law_formula g hR measurableSet_Ico (fun s y => slab R h s (-y)) ht,
    ← local_pos g hh hR he hb,
    law_formula g hR measurableSet_Ioc (slab R h) (fun _ _ => rfl)]
  congr 1
  apply lintegral_congr
  intro v
  simp only [neg_neg,add_comm]

theorem local_zero (hR : 0 < R) : localLaw f R {0} = 0 := by
  let G := fun (s y : ℝ) => (Iic (R^2)).indicator (fun _ =>
    ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) y) s
  rw [law_formula g hR (measurableSet_singleton _) G (fun _ _ => rfl)]
  have he (u : ℝ → ℝ) (hu : ∀ s > 0, u s ≠ 0) :
      (∫⁻ s in Ioi (0:ℝ), G s (u s)) = 0 := by
    have ht : EqOn (fun s => G s (u s)) (fun _ => 0) (Ioi (0:ℝ)) := by
      intro s hs
      simp [G,hu s hs]
    rw [setLIntegral_congr_fun measurableSet_Ioi ht]
    simp
  have ht : EqOn (fun v => (∫⁻ s in Ioi (0:ℝ), G s (Y f v s)) +
      ∫⁻ s in Ioi (0:ℝ), G s (-Y f v s)) (fun _ => 0) (Ioo (0:ℝ) 9) := by
    intro v hv
    dsimp only
    rw [he (Y f v) (fun _ hs => (Y_pos g hv.2 hs).ne'),
      he (fun s => -Y f v s) (fun _ hs => neg_ne_zero.mpr (Y_pos g hv.2 hs).ne'),add_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo ht]
  simp

end MountainPasses.Ridge.Sector
