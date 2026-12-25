import MountainPasses.Ridge.Area.Ordinary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

def spin (a : ℂ) (φ : ℝ → ℝ) (z : ℂ) :=
  a + (z-a)*Complex.exp ((φ (‖z-a‖^2):ℂ)*Complex.I)

variable {φ : ℝ → ℝ}

theorem spin_smooth (a : ℂ) (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (spin a φ) := by
  have hs : ContDiff ℝ ∞ (fun z : ℂ => ‖z-a‖^2) :=
    (contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)
  have hu := Complex.ofRealCLM.contDiff.comp (h.comp hs)
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Complex.contDiff_exp.comp (hu.mul contDiff_const)))

theorem spin_norm (a : ℂ) (φ : ℝ → ℝ) (z : ℂ) : ‖spin a φ z-a‖ = ‖z-a‖ := by
  rw [spin,add_sub_cancel_left,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem spin_left (a : ℂ) (φ : ℝ → ℝ) (z : ℂ) : spin a (-φ) (spin a φ z) = z := by
  rw [spin,spin_norm,spin,add_sub_cancel_left,Pi.neg_apply,Complex.ofReal_neg,neg_mul,
    mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  abel

theorem spin_point (a : ℂ) (φ : ℝ → ℝ) (r t : ℝ) :
    spin a φ (point a r t) = point a r (φ (r^2)+t) := by
  have hr : ‖point a r t-a‖^2 = r^2 := by
    rw [point_polar,add_sub_cancel_left,Complex.norm_polarCoord_symm,sq_abs]
  rw [spin,hr,point,point,add_sub_cancel_left,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

theorem periodic_shift {g : ℝ → ℝ≥0∞} (hg : Function.Periodic g (2*π)) (a : ℝ) :
    (∫⁻ t in Ioo (-π) π, g (a+t)) = ∫⁻ t in Ioo (-π) π, g t := by
  have he : (fun t => a+t) '' Ioo (-π) π = Ioo (a-π) (a+π) := by
    ext s
    constructor
    · rintro ⟨r,⟨hl,hu⟩,rfl⟩
      exact ⟨by linarith,by linarith⟩
    rintro ⟨hl,hu⟩
    exact ⟨s-a,⟨by linarith,by linarith⟩,by ring⟩
  have ht := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioo (-π) π) (f := fun t => a+t) (f' := fun _ => 1) measurableSet_Ioo
    (fun t _ => ((hasDerivAt_id' t).const_add a).hasDerivWithinAt)
    (fun _ _ _ _ eq => add_left_cancel eq) g
  rw [he, angular_shift hg] at ht
  simpa only [abs_one,ENNReal.ofReal_one,one_mul] using ht.symm

theorem polar_translate (a : ℂ) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z) = ∫⁻ r in Ioi (0:ℝ), ∫⁻ t in Ioo (-π) π,
      ENNReal.ofReal r * g (point a r t) := by
  let F := fun p : XY => ENNReal.ofReal p.1 * g (point a p.1 p.2)
  have hF : Measurable F := measurable_fst.ennreal_ofReal.mul
    (hg.comp (point_continuous a).measurable)
  calc
    _ = ∫⁻ z, g (a+z) := (lintegral_add_left_eq_self g a).symm
    _ = ∫⁻ p in polarCoord.target, F p := by
      rw [← Complex.lintegral_comp_polarCoord_symm (fun z => g (a+z))]
      simp only [F,point_polar,smul_eq_mul]
    _ = _ := by
      rw [polarCoord_target,Measure.volume_eq_prod,setLIntegral_prod _ hF.aemeasurable]

theorem spin_volume (a : ℂ) (h : ContDiff ℝ ∞ φ) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g (spin a φ z)) = ∫⁻ z, g z := by
  rw [polar_translate a (fun z => g (spin a φ z)) (hg.comp
    (spin_smooth a h).continuous.measurable),polar_translate a g hg]
  apply lintegral_congr
  intro r
  simp_rw [spin_point]
  exact periodic_shift (g := fun t => ENNReal.ofReal r * g (point a r t))
    (fun t => by dsimp only; rw [point_periodic a r t]) _

structure Relocation where
  e : ℂ ≃ₜ ℂ
  smooth : ContDiff ℝ ∞ e
  back : ContDiff ℝ ∞ e.symm
  collar : ∃ r < (1:ℝ), ∀ z : ℂ, r ≤ ‖z‖ → e z = z
  area : ∀ g : ℂ → ℝ≥0∞, Measurable g → (∫⁻ z, g (e z)) = ∫⁻ z, g z

namespace Relocation
def twist (a : ℂ) (h : ContDiff ℝ ∞ φ) {r : ℝ} (hr : ‖a‖+r < 1)
    (hs : ∀ z : ℂ, r ≤ ‖z-a‖ → φ (‖z-a‖^2) = 0) : Relocation where
  e := { toFun := spin a φ
         invFun := spin a (-φ)
         left_inv := spin_left a φ
         right_inv := by simpa only [neg_neg] using spin_left a (-φ)
         continuous_toFun := (spin_smooth a h).continuous
         continuous_invFun := (spin_smooth a h.neg).continuous }
  smooth := spin_smooth a h
  back := spin_smooth a h.neg
  collar := by
    refine ⟨_,hr,fun z hz => ?_⟩
    change spin a φ z = z
    have hd := norm_sub_norm_le z a
    rw [spin, hs z (by linarith), Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    abel
  area := spin_volume a h

def refl : Relocation where
  e := Homeomorph.refl _
  smooth := contDiff_id
  back := contDiff_id
  collar := ⟨0,zero_lt_one,fun _ _ => rfl⟩
  area _ _ := rfl

def symm (f : Relocation) : Relocation where
  e := f.e.symm
  smooth := f.back
  back := f.smooth
  collar := by
    obtain ⟨r,hr,he⟩ := f.collar
    exact ⟨r,hr,fun z hz => by rw [← he z hz, f.e.symm_apply_apply,he z hz]⟩
  area g hg := by
    have ht := f.area (g ∘ f.e.symm) (hg.comp f.e.symm.continuous.measurable)
    simpa only [Function.comp_apply,f.e.symm_apply_apply] using ht.symm

def trans (f g : Relocation) : Relocation where
  e := f.e.trans g.e
  smooth := g.smooth.comp f.smooth
  back := f.back.comp g.back
  collar := by
    obtain ⟨r,hr,he⟩ := f.collar
    obtain ⟨s,hs,hg⟩ := g.collar
    refine ⟨max r s,max_lt hr hs,fun z hz => ?_⟩
    rw [Homeomorph.trans_apply,he z (max_le_iff.mp hz).1,hg z (max_le_iff.mp hz).2]
  area k hk := (f.area (k ∘ g.e) (hk.comp g.e.continuous.measurable)).trans (g.area k hk)

theorem fix_out (f : Relocation) {z : ℂ} (hz : z ∉ inside) : f.e z = z := by
  obtain ⟨r,hr,he⟩ := f.collar
  simp only [inside,mem_ball,dist_zero_right,not_lt] at hz
  exact he z (hr.le.trans hz)

theorem preserves (f : Relocation) (z : ℂ) : f.e z ∈ inside ↔ z ∈ inside := by
  by_cases hz : z ∈ inside
  · exact iff_of_true (by
      by_contra hn
      have he : f.e.symm (f.e z) = f.e z := f.symm.fix_out hn
      rw [f.e.symm_apply_apply] at he
      exact hn (he ▸ hz)) hz
  rw [f.fix_out hz]

def motion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Relocation) (U : Set E) : Motion U ordinary ordinary where
  T _ := f.e
  S _ := f.e.symm
  smooth p _ z := f.smooth.contDiffAt.comp (p,z) contDiffAt_snd
  back p _ z := f.back.contDiffAt.comp (p,z) contDiffAt_snd
  left _ _ := f.e.symm_apply_apply
  right _ _ := f.e.apply_symm_apply
  preserves _ _ z := by
    by_cases hz : z ∈ inside
    · exact iff_of_true (inside_subset ((f.preserves z).mpr hz)) (inside_subset hz)
    rw [f.fix_out hz]
  moves _ _ g hg := by simp only [ordinary,ENNReal.ofReal_one,one_mul,f.area g hg]

end Relocation
end MountainPasses.Ridge
