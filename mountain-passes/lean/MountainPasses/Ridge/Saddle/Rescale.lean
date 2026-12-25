import MountainPasses.Ridge.Saddle.UniformJets

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type}

namespace Jet

def shift (x : E) (a : ℝ) (y : E) := x + a • y

theorem shift_sm (x : E) (a : ℝ) (y : E) : ContDiffAt ℝ ∞ (shift x a) y := by
  unfold shift
  fun_prop

theorem shift_der (x : E) (a : ℝ) : fderiv ℝ (shift x a) =
    fun _ => a • ContinuousLinearMap.id ℝ E :=
  funext fun y => (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul a).const_add x).fderiv

theorem shift_d (x : E) (a : ℝ) (y v : E) : fderiv ℝ (shift x a) y v = a • v := by
  rw [shift_der]; rfl

theorem shift_d₂ (x : E) (a : ℝ) (y v w : E) : fderiv ℝ (fderiv ℝ (shift x a)) y v w = 0 := by
  rw [shift_der,fderiv_fun_const]; rfl

variable {u : E → F} {x : E}

/-- Changing spatial and vertical scale costs one power of the spatial
factor per derivative, with no cost for translation. -/
theorem change (hu : ContDiffAt ℝ ∞ u x) (y : F) (a b : ℝ) (v w : E) :
    fderiv ℝ (shift y b ∘ u ∘ shift x a) 0 v = (b*a) • fderiv ℝ u x v ∧
    fderiv ℝ (fderiv ℝ (shift y b ∘ u ∘ shift x a)) 0 v w =
      (b*a^2) • (fderiv ℝ (fderiv ℝ u) x v w) := by
  have hz : shift x a 0 = x := by simp [shift]
  have hf : ContDiffAt ℝ ∞ u (shift x a 0) := hz.symm ▸ hu
  have ht := shift_sm x a 0
  have h := hf.comp 0 ht
  constructor
  · rw [chain (shift_sm _ _ _) h,shift_d,chain hf ht,shift_d,hz,map_smul,smul_smul]
  rw [chain₂ (shift_sm _ _ _) h,shift_d₂,add_zero,shift_d,chain₂ hf ht,
    shift_d₂,map_zero,zero_add,shift_d,shift_d,hz,map_smul,map_smul,
    ContinuousLinearMap.smul_apply,smul_smul,smul_smul,sq,mul_assoc]

theorem change_sm (hu : ContDiffAt ℝ ∞ u x) (y : F) (a b : ℝ) :
    ContDiffAt ℝ ∞ (shift y b ∘ u ∘ shift x a) 0 :=
  (shift_sm _ _ _).comp 0 ((show ContDiffAt ℝ ∞ u (shift x a 0) by simpa [shift]).comp 0
    (shift_sm _ _ _))

theorem difference {C a : ℝ} (hu : Jet u x C) (ha : 0 < a) (ha' : a ≤ 2) :
    Jet (fun y => a⁻¹ • (u (x + a • y) - u x)) 0 (2*C) := by
  have hc := hu.nonneg
  let b := -(a⁻¹ • u x)
  have he : (fun y => a⁻¹ • (u (x + a • y) - u x)) = shift b a⁻¹ ∘ u ∘ shift x a :=
    funext fun _ => by simp [shift,b,sub_eq_neg_add]
  rw [he]
  refine ⟨change_sm hu.smooth _ _ _,?_,?_,?_⟩
  · rw [← he]
    simp only [smul_zero,add_zero,sub_self,norm_zero]
    positivity
  · intro v
    rw [(change hu.smooth b a a⁻¹ v v).1,inv_mul_cancel₀ ha.ne',one_smul]
    exact (hu.first v).trans (by gcongr; linarith)
  intro v w
  rw [(change hu.smooth b a a⁻¹ v w).2,show a⁻¹ * a ^ 2 = a by field_simp,norm_smul,
    Real.norm_of_nonneg ha.le]
  calc
    _ ≤ 2*(C*‖v‖*‖w‖) := mul_le_mul ha' (hu.second v w) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem real₂ {f : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ ∞ f t) (v w : ℝ) :
    fderiv ℝ (fderiv ℝ f) t v w = w * (v * deriv (deriv f) t) := by
  have he : fderiv ℝ (deriv f) t = (fderiv ℝ (fderiv ℝ f) t).flip (1:ℝ) := by
    change fderiv ℝ (fun x => fderiv ℝ f x 1) t = _
    rw [fderiv_clm_apply (d (dsm h)) (differentiableAt_const _),fderiv_fun_const]
    simp
  have h1 : fderiv ℝ (fderiv ℝ f) t v 1 = v * deriv (deriv f) t := by
    change (fderiv ℝ (fderiv ℝ f) t).flip 1 v = _
    rw [← he,← deriv_fderiv]
    rfl
  rw [← h1]
  convert ((fderiv ℝ (fderiv ℝ f) t v).map_smul w (1:ℝ)) using 1
  simp

end Jet

theorem Gauge.normal {f : ℝ → ℝ} (h : Gauge f) {t : ℝ} (ht : 0 < t) :
    Jet (fun x => f (t*x) / f t) 1 8 := by
  have hf := h.pos ht
  let l := Jet.shift (0 : ℝ) t
  let k := Jet.shift (0 : ℝ) (f t)⁻¹
  have he : (fun x => f (t*x) / f t) = k ∘ f ∘ l :=
    funext fun _ => by simp [l,k,Jet.shift,div_eq_mul_inv,mul_comm]
  have hl : l 1 = t := by simp [l,Jet.shift]
  have hg : ContDiffAt ℝ ∞ f (l 1) := by rw [hl]; exact h.smooth ht
  have hu : ContDiffAt ℝ ∞ l 1 := Jet.shift_sm _ _ _
  have hv : ContDiffAt ℝ ∞ k ((f ∘ l) 1) := Jet.shift_sm _ _ _
  rw [he]
  refine ⟨hv.comp 1 (hg.comp 1 hu),?_,?_,?_⟩
  · rw [← he]
    norm_num [div_self hf.ne']
  · intro v
    rw [Jet.chain hv (hg.comp 1 hu),Jet.chain hg hu,hl]
    unfold k l
    rw [Jet.shift_d,Jet.shift_d,← deriv_fderiv]
    change ‖(f t)⁻¹ * ((t*v) * deriv f t)‖ ≤ _
    rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (h.dpos ht).le,Real.norm_of_nonneg (by positivity : 0 ≤ (f t)⁻¹)]
    calc
      _ = (t * deriv f t / f t) * ‖v‖ := by ring
      _ ≤ _ := by gcongr; rw [div_le_iff₀ hf]; linarith [h.high ht]
  intro v w
  rw [Jet.chain₂ hv (hg.comp 1 hu),Jet.chain₂ hg hu,hl]
  unfold k l
  rw [Jet.shift_d₂,Jet.shift_d₂,add_zero,map_zero,zero_add,Jet.shift_d,Jet.shift_d,Jet.shift_d,
    Jet.real₂ (h.smooth ht)]
  simp only [smul_eq_mul,norm_mul,Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (f t)⁻¹)]
  calc
    _ = (t^2*|deriv (deriv f) t| / f t)*‖v‖*‖w‖ := by rw [Real.norm_eq_abs (deriv _ _)]; ring
    _ ≤ _ := by gcongr; rw [div_le_iff₀ hf]; exact h.second ht

namespace BoundedJets

theorem gauge {a : ι → E → ℝ} (ha : BoundedJets a) {f : ℝ → ℝ} (h : Gauge f)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) (h0 : ∀ i, a i 0 = 1) :
    BoundedJets (fun i x => f (t i * a i x) / f (t i)) :=
  ha.compose (g := fun i x => f (t i*x) / f (t i)) (L := 8) (by norm_num)
    fun i => by rw [h0]; exact h.normal (ht i)

theorem difference {a : ι → E → F} (ha : BoundedJets a) (h0 : ∀ i, a i 0 = 0)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 2) {x : ι → F} {s : Set F}
    (hs : IsCompact s) (hx : ∀ i, x i ∈ s)
    {f : F → G} (hf : ∀ y ∈ s, ContDiffAt ℝ ∞ f y) :
    BoundedJets (fun i y => (t i)⁻¹ • (f (x i + t i • a i y) - f (x i))) := by
  obtain ⟨C,hC,h⟩ := Jet.compact hs hf
  exact ha.compose (g := fun i y => (t i)⁻¹ • (f (x i + t i • y) - f (x i)))
    (L := 2*C) (by linarith) fun i => by rw [h0]; exact (h _ (hx i)).difference (ht i) (ht' i)

end BoundedJets
end MountainPasses.Ridge
