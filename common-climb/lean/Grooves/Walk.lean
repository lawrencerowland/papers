import Grooves.Records

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open scoped NNReal
open Landscape
variable {p q : Plane} {f : Plane → ℝ} {b d : ℝ} {N : Ruler}

/-- A smooth arc needs only a finite change of clock. -/
theorem smooth_arc (N : Ruler) {γ : ℝ → Plane} (hs : ContDiff ℝ ∞ γ)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frame)
    (h0 : γ 0 = p) (h1 : γ 1 = q)
    (hm : AntitoneOn (f ∘ γ) (Icc (0:ℝ) 1)) :
    ∃ d, legible N f p q d (f p-f q) := by
  obtain ⟨k,hk⟩ := Water.Thread.compact_lip hs (K:=Icc (0:ℝ) 1) isCompact_Icc (convex_Icc _ _)
  let c (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t
  have hc (t : ℝ) : c t ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one t).property
  have hc' (t) (ht : t ∈ Icc (0:ℝ) 1) : c t = t := by
    simp [c,projIcc,ht.1,ht.2]
  have hA : (γ ∘ c) 0 = p := by rw [Function.comp_apply,hc' 0 (by simp),h0]
  have hB : (γ ∘ c) 1 = q := by rw [Function.comp_apply,hc' 1 (by simp),h1]
  let D : ℝ := 2*(k:ℝ)+1
  have hD : 0 < D := by unfold D; positivity
  have speed (s t : ℝ) : N.step ((γ ∘ c) s) ((γ ∘ c) t) ≤ D * |s-t| := by
    have hu := (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul s t
    rw [Subtype.dist_eq,NNReal.coe_one,one_mul] at hu
    have hv := (hk.dist_le_mul _ (hc s) _ (hc t)).trans
      (mul_le_mul_of_nonneg_left hu k.coe_nonneg)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq] at hv
    exact (N.upper _ _).trans (by
      simp only [Function.comp_apply,D]
      linarith [(max_le_iff.mp hv).1,(max_le_iff.mp hv).2,abs_nonneg (s-t)])
  obtain ⟨T,hT⟩ := Landscape.fixed_segment hD (fun t _ => hi _ (hc t)) speed hA hB
  refine ⟨D,T,hT _ _ ⟨fun t => -f ((γ ∘ c) t),?_,?_⟩⟩
  · simp only [hA,hB];linarith
  intro s t ha hst hb
  simp only [Function.comp_apply,hc' s ⟨ha,hst.trans hb⟩,hc' t ⟨ha.trans hst,hb⟩]
  have h := hm ⟨ha,hst.trans hb⟩ ⟨ha.trans hst,hb⟩ hst
  simp only [Function.comp_apply] at h
  constructor <;> linarith

/-- Reverse a path. The amount of ascent is the descent plus the endpoint change. -/
theorem turn_back (h : legible N f p q d (f p - f q)) : legible N f q p d 0 := by
  obtain ⟨T,w,hw,hi⟩ := h
  let U : Journey N q p d := {
    go := fun t => T.go (d-t)
    nonneg := T.nonneg
    start := by rw [sub_zero,T.stop]
    stop := by rw [sub_self,T.start]
    inside := fun _ => T.inside _
    speed := by
      intro s t hst
      rw [N.step_comm]
      exact (T.speed _ _ (by linarith)).trans (by linarith) }
  refine ⟨U,fun t => -w (d-t)-f (T.go (d-t)),?_,?_⟩
  · simp only [sub_zero,sub_self,T.start,T.stop]
    linarith
  intro s t ha hst hb
  obtain ⟨h1,h2⟩ := hi (d-t) (d-s) (by linarith) (by linarith) (by linarith)
  simp only [Function.comp_apply,U] at *
  constructor <;> linarith

def flank (σ t : ℝ) : Plane := (σ,σ+t/4)
def bend (σ t : ℝ) : Plane := (σ*(1-t),(1+σ/4)*centre (σ*(1-t)))
def lowRidge (u : ℝ) := 401 + (399-1/16) * (centre u)^2 - (u^2-1)^2

theorem lowRidge_mono : MonotoneOn lowRidge (Icc (0:ℝ) 1) := by
  intro s hs t ht h
  have h0 := centre_mono hs.1
  rw [centre_zero] at h0
  have h1 := pow_le_pow_left₀ h0 (centre_mono h) 2
  have h2 := pow_le_pow_left₀ hs.1 h 2
  have h3 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have h4 := pow_le_pow_left₀ (sub_nonneg.mpr h3) (sub_le_sub_left h2 (1:ℝ)) 2
  unfold lowRidge
  nlinarith

variable (B : Pulse) {σ t : ℝ}
theorem flank_eq (he : σ = -1 ∨ σ = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    hill B (flank σ t) = 800 - (t/4)^2 := by
  have h : centre σ = σ := by
    rcases he with rfl|rfl
    · exact centre_left (by norm_num)
    exact centre_right (by norm_num)
  have hx : |σ| ≤ 1.6 := by rcases he with rfl|rfl <;> norm_num
  have hy : |σ+t/4| ≤ 1.6 := by
    rw [abs_le]
    rcases he with rfl|rfl <;> constructor <;> linarith [ht.1,ht.2]
  have hv : off σ (σ+t/4) = t/4 := by rw [off,h];ring
  rw [flank,uncut B hx hy,loss_axis B he (by rw [hv];linarith [ht.1]),plain,crown,h,hv]
  rcases he with rfl|rfl <;> ring

theorem bend_eq (he : σ = -1 ∨ σ = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    hill B (bend σ t) = lowRidge (1-t) := by
  set x := σ*(1-t)
  set y := (1+σ/4)*centre x
  have hx : |x| ≤ 1.6 := by
    rw [abs_le]; unfold x
    rcases he with rfl|rfl <;> constructor <;> linarith [ht.1,ht.2]
  have hy : |y| ≤ 1.6 := by
    obtain ⟨ha,hb⟩ := abs_le.mp (centre_bound x)
    rw [abs_le];unfold y
    rcases he with h|h <;> rw [h] <;> constructor <;> linarith
  have hv : off x y ^ 2 = (centre x)^2/16 := by
    unfold off y
    rcases he with h|h <;> rw [h] <;> ring
  have hr : 1/32 ≤ rad x y := by
    rw [rad,hv]
    by_cases h : 1/2 ≤ |x|
    · have hc : centre x ^ 2 = 1 := by
        rcases le_abs.mp h with k|k
        · rw [centre_right k,one_pow]
        rw [centre_left (by linarith)]; norm_num
      nlinarith [sq_nonneg (x^2-1)]
    have hx' : x^2 ≤ 1/4 := by nlinarith [sq_abs x,abs_nonneg x]
    nlinarith [sq_nonneg (centre x),sq_nonneg (x^2)]
  change hill B (x,y) = _
  rw [uncut B hx hy,loss_zero B hr,plain,crown,hv,lowRidge]
  unfold x
  rcases he with h|h <;> simp only [h,one_mul,neg_one_mul,centre_odd,neg_sq] <;> ring


theorem down (N : Ruler) (he : σ = -1 ∨ σ = 1) :
    ∃ d, legible N (hill B) (σ,σ) (0,0) d (hill B (σ,σ)-hill B (0,0)) := by
  have hc : centre σ = σ := by
    rcases he with rfl|rfl
    · exact centre_left (by norm_num)
    exact centre_right (by norm_num)
  have ha : ∃ d, legible N (hill B) (σ,σ) (σ,σ+1/4) d
      (hill B (σ,σ)-hill B (σ,σ+1/4)) := by
    apply smooth_arc N (γ:=flank σ) (by unfold flank;fun_prop) _
      (by simp [flank]) (by simp [flank])
    · intro s hs t ht h
      rw [Function.comp_apply,Function.comp_apply,flank_eq B he ht,flank_eq B he hs]
      exact sub_le_sub_left (pow_le_pow_left₀ (by linarith [hs.1]) (by linarith) 2) _
    intro t ht
    rw [← square_eq]
    change σ ∈ strip ∧ σ+t/4 ∈ strip
    rcases he with rfl|rfl <;> refine ⟨by norm_num [strip],?_,?_⟩ <;> linarith [ht.1,ht.2]
  have hb : ∃ d, legible N (hill B) (σ,σ+1/4) (0,0) d
      (hill B (σ,σ+1/4)-hill B (0,0)) := by
    have h0 : bend σ 0 = (σ,σ+1/4) := by
      simp only [bend,sub_zero,mul_one,hc]
      rcases he with rfl|rfl <;> norm_num
    apply smooth_arc N (γ:=bend σ) (by unfold bend;fun_prop) _ h0 (by simp [bend,centre_zero])
    · intro s hs t ht h
      rw [Function.comp_apply,Function.comp_apply,bend_eq B he ht,bend_eq B he hs]
      exact lowRidge_mono ⟨by linarith [ht.2],by linarith [ht.1]⟩
        ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith)
    intro t ht
    rw [← square_eq]
    change σ*(1-t) ∈ strip ∧ (1+σ/4)*centre (σ*(1-t)) ∈ strip
    obtain ⟨hl,hr⟩ := abs_le.mp (centre_bound (σ*(1-t)))
    rcases he with rfl|rfl <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [ht.1,ht.2]
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  exact ⟨d+e,by simpa only [sub_add_sub_cancel] using hd.join he⟩

theorem middle : hill B (0,0) = 400 := by
  have h : 1/32 ≤ rad 0 0 := by norm_num [rad,off,centre_zero]
  rw [uncut B (by norm_num) (by norm_num),loss_zero B h]
  norm_num [plain,crown,centre_zero,off]

theorem mid_le (y : ℝ) : hill B (0,y) ≤ 400 := by
  have h : groundModel B 0 y ≤ 400 := by
    unfold groundModel plain crown
    rw [centre_zero]
    linarith [sq_nonneg (off 0 y),(loss_bounds B 0 y).1]
  simp only [hill,edge_one (show |(0:ℝ)| ≤ 1.6 by norm_num),one_mul]
  exact (mul_le_mul_of_nonneg_left h (Climb.Ring.edge_nn y)).trans
    (mul_le_of_le_one_left (by norm_num) (edge_le y))

theorem known (N : Ruler) : ∃ d, fitsR N (hill B) d 400 := by
  obtain ⟨d,hd⟩ := down B N (σ:=-1) (Or.inl rfl)
  obtain ⟨e,he⟩ := down B N (σ:=1) (Or.inr rfl)
  have h := hd.join (turn_back he)
  rw [left,middle,add_zero,show (800:ℝ)-400 = 400 by norm_num] at h
  exact ⟨_,h⟩

theorem cross_middle (T : Journey N P Q d) :
    ∃ s ∈ Icc (0:ℝ) d, (T.go s).1 = 0 := by
  have hz : 0 ∈ Icc (T.go 0).1 (T.go d).1 := by
    rw [T.start,T.stop];norm_num [P,Q]
  exact intermediate_value_Icc T.nonneg (Route.Gate.continuous_journey T).fst.continuousOn hz

theorem cheapest (h : fitsR N (hill B) d b) : 400 ≤ b := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨s,hs,eq⟩ := cross_middle T
  have k := cost_at (admissible B) ht hs
  rw [show T.go s = (0,(T.go s).2) from Prod.ext eq rfl] at k
  linarith [mid_le B (T.go s).2]

theorem actual_pass (hf : Admissible f) (he : ∀ y, f (0,y) ≤ 400)
    (hc : fitsR N f d 400) : bestPass f = 400 := by
  have ha := Readings.on_foot (Detours.Descent.floor_of_budget hf
    (Detours.Descent.fits_iff.mp (to_coord hc)))
  norm_num at ha
  refine le_antisymm (csSup_le (floors_nonempty hf) ?_) (le_csSup (floors_bdd f) ha)
  rintro a ⟨X,Y,hw,h⟩
  have hx : (0:ℝ) ∈ Icc (X (-1)) (X 1) := by
    rw [hw.2.2.1,hw.2.2.2.2.1]
    norm_num
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.1 hx
  have hh := h t ht
  rw [ht'] at hh
  exact hh.trans (he _)

theorem passes : bestPass (hill B) = 400 ∧ bestPass (turn (hill B)) = 400 := by
  obtain ⟨d,hd⟩ := known B euclidean
  refine ⟨actual_pass (admissible B) (mid_le B) hd,
    actual_pass (turn_ok (admissible B)) ?_ (fits_turn (admissible B) hd)⟩
  intro y
  rw [turn_xy,neg_zero]
  exact mid_le _ _

end Grooves
