import MountainPasses.Ridge.Area.Cumulative
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge
abbrev XY := ℝ × ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! A transport in a fixed interior square. The whole diameter is fixed,
so we do not have to move the critical sites as parameters change. -/

def exterior (z : XY) : Prop := 1/2 ≤ |z.1| ∨ 1/2 ≤ |z.2|

def SmoothAtAll {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (U : Set E) (w : E → F → G) : Prop :=
  ∀ p ∈ U, ∀ t, ContDiffAt ℝ ∞ (Function.uncurry w) (p,t)

omit [FiniteDimensional ℝ E] in
theorem SmoothAtAll.slice {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} {w : E → F → G}
    (h : SmoothAtAll U w) {p : E} (hp : p ∈ U) : ContDiff ℝ ∞ (w p) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (h p hp t).comp t (contDiffAt_const.prodMk contDiffAt_id)

def Transfers {P : Type} [MeasureSpace P]
    (w v : P → ℝ) (T : P → P) : Prop :=
  ∀ g : P → ℝ≥0∞, Measurable g →
    (∫⁻ x, ENNReal.ofReal (w x) * g (T x)) =
      ∫⁻ y, ENNReal.ofReal (v y) * g y

variable {U : Set E} {w v k : E → XY → ℝ}

structure BoxMap (U : Set E) (w v : E → XY → ℝ) where
  T : E → XY → XY
  S : E → XY → XY
  smooth : SmoothAtAll U T
  back : SmoothAtAll U S
  left : ∀ p ∈ U, ∀ z, S p (T p z) = z
  right : ∀ p ∈ U, ∀ z, T p (S p z) = z
  off : ∀ p ∈ U, ∀ z, exterior z → T p z = z
  axis : ∀ p ∈ U, ∀ x, T p (x,0) = (x,0)
  moves : ∀ p ∈ U, Transfers (w p) (v p) (T p)

omit [FiniteDimensional ℝ E] in
theorem smooth_comp {T S : E → XY → XY} (ht : SmoothAtAll U T) (hs : SmoothAtAll U S) :
    SmoothAtAll U (fun p z => S p (T p z)) := fun p hp z =>
  (hs p hp (T p z)).comp (g := Function.uncurry S) (p,z) (contDiffAt_fst.prodMk (ht p hp z))

def BoxMap.trans (f : BoxMap U w v) (g : BoxMap U v k) : BoxMap U w k where
  T p z := g.T p (f.T p z)
  S p z := f.S p (g.S p z)
  smooth := smooth_comp f.smooth g.smooth
  back := smooth_comp g.back f.back
  left p hp z := by rw [g.left p hp, f.left p hp]
  right p hp z := by rw [f.right p hp, g.right p hp]
  off p hp z hz := by rw [f.off p hp z hz, g.off p hp z hz]
  axis p hp x := by rw [f.axis p hp, g.axis p hp]
  moves p hp h hh :=
    (f.moves p hp (h ∘ g.T p) (hh.comp (g.smooth.slice hp).continuous.measurable)).trans
      (g.moves p hp h hh)

def BoxMap.symm (f : BoxMap U w v) : BoxMap U v w where
  T := f.S
  S := f.T
  smooth := f.back
  back := f.smooth
  left := f.right
  right := f.left
  off p hp z hz := by simpa only [f.off p hp z hz] using f.left p hp z
  axis p hp x := by simpa only [f.axis p hp x] using f.left p hp (x,0)
  moves p hp h hh := by
    have ht := f.moves p hp (h ∘ f.S p) (hh.comp (f.back.slice hp).continuous.measurable)
    simp only [Function.comp_apply, f.left p hp] at ht
    exact ht.symm

def col (w : E → XY → ℝ) (q : E × ℝ) (y : ℝ) := w q.1 (q.2,y)
def vertical (w v : E → XY → ℝ) (p : E) (z : XY) : XY :=
  (z.1,shift (1/2) (col w (p,z.1)) (col v (p,z.1)) z.2)

def Aligned (U : Set E) (w v : E → XY → ℝ) :=
  ∀ p ∈ U, ∀ x, Matching (1/2) (col w (p,x)) (col v (p,x))

omit [FiniteDimensional ℝ E] in
theorem smooth_col (hw : SmoothAtAll U w) :
    SmoothAtAll (U ×ˢ (univ : Set ℝ)) (col w) := by
  rintro ⟨p,x⟩ hp y
  exact (hw p hp.1 (x,y)).comp ((p,x),y)
    (show ContDiffAt ℝ ∞ (fun z : (E × ℝ) × ℝ => (z.1.1,z.1.2,z.2)) ((p,x),y) by
      fun_prop)

theorem vertical_smooth (ho : IsOpen U) (hw : SmoothAtAll U w) (hv : SmoothAtAll U v)
    (h : Aligned U w v) : SmoothAtAll U (vertical w v) := by
  rintro p hp ⟨x,y⟩
  have hs := shift_smooth (b := 1/2) (ho.prod isOpen_univ) (smooth_col hw) (smooth_col hv)
    (fun q hq => h q.1 hq.1 q.2) (p := (p,x)) ⟨hp,mem_univ _⟩ y
  exact (show ContDiffAt ℝ ∞ (fun z : E × XY => z.2.1) (p,x,y) by fun_prop).prodMk
    (hs.comp (g := fun q : (E × ℝ) × ℝ => shift (1/2) (col w q.1) (col v q.1) q.2) (p,x,y)
      (show ContDiffAt ℝ ∞ (fun z : E × XY => ((z.1,z.2.1),z.2.2)) (p,x,y) by fun_prop))

omit [FiniteDimensional ℝ E] in
theorem vertical_transfers {p : E} (hp : p ∈ U) (hw : SmoothAtAll U w)
    (hv : SmoothAtAll U v) (ht : SmoothAtAll U (vertical w v))
    (h : Aligned U w v) : Transfers (w p) (v p) (vertical w v p) := by
  intro g hg
  have h1 := (hw.slice hp).continuous.measurable.ennreal_ofReal.mul
    (hg.comp (ht.slice hp).continuous.measurable)
  have h2 := (hv.slice hp).continuous.measurable.ennreal_ofReal.mul hg
  refine (lintegral_prod _ h1.aemeasurable).trans (Eq.trans ?_
    (lintegral_prod _ h2.aemeasurable).symm)
  exact lintegral_congr fun x => (h p hp x).transfer (fun y => g (x,y))

theorem shift_self (b : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x) (x : ℝ) :
    shift b w w x = x :=
  Function.leftInverse_invFun (cum_inj hw hp b).injective x

def verticalBox (ho : IsOpen U) (hw : SmoothAtAll U w) (hv : SmoothAtAll U v)
    (h : Aligned U w v)
    (he : ∀ p ∈ U, ∀ z, exterior z → w p z = v p z)
    (ew : ∀ p ∈ U, ∀ x, Function.Even (col w (p,x)))
    (ev : ∀ p ∈ U, ∀ x, Function.Even (col v (p,x))) : BoxMap U w v where
  T := vertical w v
  S := vertical v w
  smooth := vertical_smooth ho hw hv h
  back := vertical_smooth ho hv hw fun p hp x => (h p hp x).symm
  left p hp z := Prod.ext rfl ((h p hp z.1).inverse z.2)
  right p hp z := Prod.ext rfl ((h p hp z.1).symm.inverse z.2)
  off p hp z hz := by
    refine Prod.ext rfl ?_
    rcases hz with hz|hz
    · have heq : col w (p,z.1) = col v (p,z.1) := funext fun y => he p hp (z.1,y) (.inl hz)
      simp only [vertical,heq,shift_self _ (h p hp _).hv (h p hp _).vp]
    exact (h p hp _).fix _ hz
  axis p hp x := Prod.ext rfl ((h p hp x).fix_zero (ew p hp x) (ev p hp x))
  moves _ hp := vertical_transfers hp hw hv (vertical_smooth ho hw hv h) h

def flipXY (w : E → XY → ℝ) (p : E) (z : XY) := w p z.swap

omit [FiniteDimensional ℝ E] in
theorem smooth_flip (hw : SmoothAtAll U w) : SmoothAtAll U (flipXY w) :=
  fun p hp z => (hw p hp z.swap).comp (g := Function.uncurry w) (p,z)
    (show ContDiffAt ℝ ∞ (fun q : E × XY => (q.1,q.2.2,q.2.1)) (p,z) by fun_prop)

def horizontal (w v : E → XY → ℝ) (p : E) (z : XY) :=
  (vertical (flipXY w) (flipXY v) p z.swap).swap

theorem horizontal_smooth (ho : IsOpen U) (hw : SmoothAtAll U w) (hv : SmoothAtAll U v)
    (h : Aligned U (flipXY w) (flipXY v)) : SmoothAtAll U (horizontal w v) := by
  intro p hp z
  have hh := vertical_smooth ho (smooth_flip hw) (smooth_flip hv) h p hp z.swap
  have hs := hh.comp (p,z)
    (show ContDiffAt ℝ ∞ (fun q : E × XY => (q.1,q.2.2,q.2.1)) (p,z) by fun_prop)
  exact hs.snd.prodMk hs.fst

def horizontalBox (ho : IsOpen U) (hw : SmoothAtAll U w) (hv : SmoothAtAll U v)
    (h : Aligned U (flipXY w) (flipXY v))
    (he : ∀ p ∈ U, ∀ z, exterior z → w p z = v p z)
    (hd : ∀ p ∈ U, ∀ x, w p (x,0) = v p (x,0)) : BoxMap U w v where
  T := horizontal w v
  S := horizontal v w
  smooth := horizontal_smooth ho hw hv h
  back := horizontal_smooth ho hv hw fun p hp x => (h p hp x).symm
  left p hp z := Prod.ext ((h p hp z.2).inverse z.1) rfl
  right p hp z := Prod.ext ((h p hp z.2).symm.inverse z.1) rfl
  off p hp z hz := by
    refine Prod.ext ?_ rfl
    rcases hz with hz|hz
    · exact (h p hp z.2).fix _ hz
    have heq : col (flipXY w) (p,z.2) = col (flipXY v) (p,z.2) :=
      funext fun x => he p hp (x,z.2) (.inr hz)
    change shift _ (col (flipXY w) (p,z.2)) _ _ = _
    rw [heq]
    exact shift_self _ (h p hp z.2).hv (h p hp z.2).vp _
  axis p hp x := by
    refine Prod.ext ?_ rfl
    have heq : col (flipXY w) (p,0) = col (flipXY v) (p,0) := funext (hd p hp)
    change shift _ (col (flipXY w) (p,0)) _ _ = _
    rw [heq]
    exact shift_self _ (h p hp 0).hv (h p hp 0).vp _
  moves p hp g hg := by
    have ht := horizontal_smooth ho hw hv h
    have h1 := (hw.slice hp).continuous.measurable.ennreal_ofReal.mul
      (hg.comp (ht.slice hp).continuous.measurable)
    have h2 := (hv.slice hp).continuous.measurable.ennreal_ofReal.mul hg
    refine (lintegral_prod_symm _ h1.aemeasurable).trans (Eq.trans ?_
      (lintegral_prod_symm _ h2.aemeasurable).symm)
    exact lintegral_congr fun y => (h p hp y).transfer (fun x => g (x,y))

end MountainPasses.Ridge
