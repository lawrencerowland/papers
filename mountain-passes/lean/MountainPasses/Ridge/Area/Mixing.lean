import MountainPasses.Ridge.Area.Notch

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

/-! The intermediate density has the original column masses. A notch along
the diameter ensures the horizontal motion there is exactly zero. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def marginal (w : E → XY → ℝ) (p : E) (x : ℝ) := mean (col w (p,x))
def boxMass (w : E → XY → ℝ) (p : E) := mean (marginal w p)
def mix (a c : E → ℝ) (w : E → XY → ℝ) (p : E) (z : XY) :=
  c p + (marginal w p z.1 - c p) * strip (a p) z.2

structure Background (U : Set E) (a c : E → ℝ) : Prop where
  op : IsOpen U
  sm : ∀ p ∈ U, ContDiffAt ℝ ∞ c p
  width : ∀ p ∈ U, ContDiffAt ℝ ∞ a p
  pos : ∀ p ∈ U, 0 < c p
  small : ∀ p ∈ U, a p ∈ Ioc (0:ℝ) (1/8)

structure BoxWeight (U : Set E) (a c : E → ℝ) (w : E → XY → ℝ) : Prop
    extends Background U a c where
  smooth : SmoothAtAll U w
  even : ∀ p ∈ U, ∀ x, Function.Even (col w (p,x))
  edge : ∀ p ∈ U, ∀ z, exterior z → w p z = c p
  lower : ∀ p ∈ U, ∀ z, 4*a p*c p < w p z

namespace BoxWeight

variable {U : Set E} {a c : E → ℝ} {w v : E → XY → ℝ} {p : E}
variable (h : BoxWeight U a c w)
include h

omit [FiniteDimensional ℝ E] in
theorem wp (hp : p ∈ U) (z) : 0 < w p z :=
  lt_trans (mul_pos (mul_pos (by norm_num) (h.small p hp).1) (h.pos p hp)) (h.lower p hp z)

theorem marginal_smooth : SmoothAtAll U (marginal w) := by
  intro p hp x
  exact smooth_interval (h.op.prod isOpen_univ) (smooth_col h.smooth)
    _ _ (p := (p,x)) ⟨hp,mem_univ _⟩

omit [FiniteDimensional ℝ E] in
theorem marginal_edge (hp : p ∈ U) {x : ℝ} (hx : 1/2 ≤ |x|) : marginal w p x = c p := by
  have he : col w (p,x) = fun _ => c p := funext fun y => h.edge p hp (x,y) (Or.inl hx)
  rw [marginal,he,mean_const]

omit [FiniteDimensional ℝ E] in
theorem col_cont (hp : p ∈ U) (x : ℝ) : Continuous (col w (p,x)) :=
  ((smooth_col h.smooth).slice (p := (p,x)) ⟨hp,mem_univ _⟩).continuous

omit [FiniteDimensional ℝ E] in
theorem marginal_lower (hp : p ∈ U) (x : ℝ) :
    4*a p*c p < marginal w p x := by
  have hc := h.col_cont hp x
  let b := 4*a p*c p
  have hs : 0 < mean (fun y => col w (p,x) y - b) :=
    intervalIntegral.integral_pos (by norm_num) (hc.sub continuous_const).continuousOn
      (fun y _ => (sub_pos.mpr (h.lower p hp (x,y))).le)
      ⟨0,by norm_num,sub_pos.mpr (h.lower p hp (x,0))⟩
  unfold mean at hs
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const] at hs
  change 0 < marginal w p x - mean (fun _ => b) at hs
  rw [mean_const] at hs
  exact sub_pos.mp hs

omit [FiniteDimensional ℝ E] in
theorem mix_pos (hp : p ∈ U) (z) : 0 < mix a c w p z :=
  strip_pos (h.small p hp).1 (h.small p hp).2 (h.pos p hp)
    (h.marginal_lower hp z.1) z.2

theorem smooth_mix : SmoothAtAll U (mix a c w) := by
  intro p hp z
  have hm := (h.marginal_smooth p hp z.1).comp (p,z)
    (show ContDiffAt ℝ ∞ (fun q : E × XY => (q.1,q.2.1)) (p,z) by fun_prop)
  have hs := (strip_smooth (h.small p hp).1 (h.small p hp).2 z.2).comp (p,z)
    (((h.width p hp).comp (p,z) contDiffAt_fst).prodMk contDiffAt_snd.snd)
  have hc := (h.sm p hp).comp (p,z) (contDiffAt_fst (F := XY))
  exact hc.add ((hm.sub hc).mul hs)

omit [FiniteDimensional ℝ E] in
theorem mix_edge (hp : p ∈ U) (z : XY) (hz : exterior z) : mix a c w p z = c p := by
  rcases hz with hx|hy
  · rw [mix, h.marginal_edge hp hx, sub_self, zero_mul,add_zero]
  rw [mix,strip,notch_off (h.small p hp).1 hy,zero_div,mul_zero,add_zero]

def rise (h : BoxWeight U a c w) : BoxMap U w (mix a c w) := by
  have off : ∀ p ∈ U, ∀ z, exterior z → w p z = mix a c w p z :=
    fun p hp z hz => (h.edge p hp z hz).trans (h.mix_edge hp z hz).symm
  refine verticalBox h.op h.smooth h.smooth_mix ?_ off h.even ?_
  · intro p hp x
    refine ⟨h.col_cont hp x, ((smooth_col h.smooth_mix).slice
      (p := (p,x)) ⟨hp, mem_univ _⟩).continuous, fun y => h.wp hp (x,y),
      fun y => h.mix_pos hp (x,y),fun y hy => off p hp (x,y) (.inr hy),?_⟩
    change marginal w p x =
      mean (fun y => c p + (marginal w p x - c p) * strip (a p) y)
    rw [mean_affine (strip_cont (h.small p hp).1 (h.small p hp).2),
      strip_mean (h.small p hp).1 (h.small p hp).2]
    ring
  · intro p hp x y
    simp only [col,mix,strip,notch_even _ _]

theorem row (hp : p ∈ U) (y : ℝ) :
    mean (fun x => mix a c w p (x,y)) =
      (c p - c p * strip (a p) y) + strip (a p) y * boxMass w p := by
  have he : (fun x => mix a c w p (x,y)) =
      fun x => c p - c p * strip (a p) y + strip (a p) y * marginal w p x := by
    ext x
    unfold mix
    ring
  rw [he, mean_affine (h.marginal_smooth.slice hp).continuous]
  rfl

def connect (h : BoxWeight U a c w) (g : BoxWeight U a c v) (m : ∀ p ∈ U, boxMass w p = boxMass v p) :
    BoxMap U w v := by
  have off : ∀ p ∈ U, ∀ z, exterior z → mix a c w p z = mix a c v p z :=
    fun _ hp z hz => (h.mix_edge hp z hz).trans (g.mix_edge hp z hz).symm
  refine h.rise.trans ((horizontalBox h.op h.smooth_mix g.smooth_mix ?_ off ?_).trans g.rise.symm)
  · intro p hp y
    refine ⟨((smooth_col (smooth_flip h.smooth_mix)).slice (p := (p,y)) ⟨hp,mem_univ _⟩).continuous,
      ((smooth_col (smooth_flip g.smooth_mix)).slice (p := (p,y)) ⟨hp,mem_univ _⟩).continuous,
      fun x => h.mix_pos hp (x,y),fun x => g.mix_pos hp (x,y),
      fun x hx => off p hp (x,y) (.inl hx), ?_⟩
    change mean (fun x => mix a c w p (x,y)) = mean (fun x => mix a c v p (x,y))
    rw [h.row hp,g.row hp,m p hp]
  · intro p hp x
    have he : strip (a p) 0 = 0 := by
      simp [strip,notch,Real.smoothTransition.zero_of_nonpos (show (0:ℝ) ≤ 0 from le_rfl)]
    simp only [mix,he,mul_zero]

end BoxWeight
end MountainPasses.Ridge
