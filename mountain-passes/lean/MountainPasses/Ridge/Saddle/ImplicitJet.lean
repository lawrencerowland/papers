import MountainPasses.Ridge.Saddle.UniformJets

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type}

namespace Jet

theorem vertical {l : ℝ × E →L[ℝ] ℝ} (hl : 1/2 ≤ l (1,0)) (t : ℝ) :
    ‖t‖ ≤ 2 * ‖l (t,0)‖ := by
  rw [show (t,(0 : E)) = t • ((1:ℝ),(0:E)) by simp, map_smul,norm_smul,
    Real.norm_of_nonneg (by linarith : 0 ≤ l (1,0))]
  nlinarith [norm_nonneg t]

theorem implicit {u : E → ℝ} {p : ℝ × E → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (h : Jet p 0 C) (hv : 1/2 ≤ fderiv ℝ p 0 (1,0))
    (hu : ContDiffAt ℝ ∞ u 0) (h0 : u 0 = 0)
    (he : ∀ᶠ x in 𝓝 0, p (u x,x) = 0) :
    Jet u 0 (2*C*(2*C)^2) := by
  let j := fun x => (u x,x)
  have hj : ContDiffAt ℝ ∞ j 0 := hu.prodMk contDiffAt_id
  have hj0 : j 0 = 0 := Prod.ext h0 rfl
  have hp : ContDiffAt ℝ ∞ p (j 0) := by rw [hj0]; exact h.smooth
  have heq : p ∘ j =ᶠ[𝓝 0] fun _ => (0:ℝ) := he
  have hd (v : E) : fderiv ℝ j 0 v = (fderiv ℝ u 0 v,v) := by
    rw [show j = fun x => (u x,id x) by rfl,prod hu contDiffAt_id,fderiv_id]
    rfl
  have hf (v : E) : ‖fderiv ℝ u 0 v‖ ≤ 2*C*‖v‖ := by
    have hz := chain hp hj v
    rw [heq.fderiv_eq,fderiv_fun_const,hj0,hd] at hz
    have hm : fderiv ℝ p 0 (fderiv ℝ u 0 v,0) = - fderiv ℝ p 0 (0,v) := by
      rw [eq_neg_iff_add_eq_zero,← map_add,Prod.mk_add_mk,add_zero,zero_add]
      exact hz.symm
    refine (vertical hv _).trans ?_
    rw [hm,norm_neg,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] using h.first (0,v)
  have hC' : 1 ≤ 2*C := by linarith
  have hC'' : 0 ≤ 2*C := by linarith
  have hC₃ : 2*C ≤ 2*C*(2*C)^2 := le_mul_of_one_le_right hC'' (one_le_pow₀ hC')
  have hjd (v : E) : ‖fderiv ℝ j 0 v‖ ≤ 2*C*‖v‖ := by
    rw [hd, Prod.norm_mk]
    exact max_le (hf _) (le_mul_of_one_le_left (norm_nonneg _) hC')
  refine ⟨hu,by rw [h0,norm_zero]; exact hC''.trans hC₃,
    fun v => (hf v).trans (mul_le_mul_of_nonneg_right hC₃ (norm_nonneg _)),?_⟩
  intro v w
  have hd₂ : fderiv ℝ (fderiv ℝ j) 0 v w = (fderiv ℝ (fderiv ℝ u) 0 v w,0) := by
    rw [show j = fun x => (u x,id x) by rfl,prod₂ hu contDiffAt_id]
    have hid : fderiv ℝ (@id E) = fun _ => ContinuousLinearMap.id ℝ E := funext fun _ => fderiv_id
    rw [hid,fderiv_fun_const]
    rfl
  have hz := chain₂ hp hj v w
  rw [heq.fderiv.fderiv_eq,fderiv_fun_const,hj0,hd₂] at hz
  have hz0 : fderiv ℝ (0 : E → E →L[ℝ] ℝ) 0 v w = 0 := by
    change fderiv ℝ (fun _ : E => (0 : E →L[ℝ] ℝ)) 0 v w = _
    rw [fderiv_fun_const]; rfl
  rw [hz0] at hz
  refine (vertical hv _).trans ?_
  rw [eq_neg_of_add_eq_zero_left hz.symm,norm_neg]
  have hc : 0 ≤ C := by linarith
  calc
    _ ≤ 2*(C*‖fderiv ℝ j 0 v‖*‖fderiv ℝ j 0 w‖) := by gcongr; exact h.second _ _
    _ ≤ 2*(C*(2*C*‖v‖)*(2*C*‖w‖)) := by gcongr <;> apply hjd
    _ = _ := by ring

end Jet

theorem BoundedJets.implicit {u : ι → E → ℝ} {p : ι → ℝ × E → ℝ} (h : BoundedJets p)
    (hv : ∀ i, 1/2 ≤ fderiv ℝ (p i) 0 (1,0))
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i) 0) (h0 : ∀ i, u i 0 = 0)
    (he : ∀ i, ∀ᶠ x in 𝓝 0, p i (u i x,x) = 0) : BoundedJets u := by
  obtain ⟨C,hC,hp⟩ := h
  have hc : 1 ≤ 2*C := by linarith
  exact ⟨_,one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (n := 2) hc),
    fun i => Jet.implicit hC (hp i) (hv i) (hu i) (h0 i) (he i)⟩

end MountainPasses.Ridge
