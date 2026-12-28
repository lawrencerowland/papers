import Grooves.Records

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
variable {p q z : Plane} {f : Plane → ℝ} {L B C d e : ℝ} {N : Ruler}

/-- Vertical metres per horizontal kilometre, in the Euclidean metric. -/
def SlopeCap (f : Plane → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ p ∈ frame, ∀ q ∈ frame, |f p - f q| ≤ L * euclidean.step p q

theorem has_cap (hf : Admissible f) : ∃ L, SlopeCap f L := by
  obtain ⟨L,hL,hu⟩ := Climb.Map.lip_on hf
  refine ⟨L,hL,?_⟩
  intro x hx y hy
  apply (hu x hx y hy).trans
  apply mul_le_mul_of_nonneg_left _ hL
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (euclidean.horiz _ _) (euclidean.vert _ _)

theorem bigger_cap (h : SlopeCap f L) (h' : L ≤ B) : SlopeCap f B := by
  refine ⟨h.1.trans h',?_⟩
  intro x hx y hy
  exact (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right h'
    ((abs_nonneg _).trans (euclidean.horiz _ _)))

/-- Witness-preserving gluing. This is Landscape.Many.join_bill
    with the same proof for an arbitrary ruler. -/
theorem combine {T : Journey N p q d} {U : Journey N q z e}
    (h : Account (f ∘ T.go) 0 d B) (h' : Account (f ∘ U.go) 0 e C) :
    Account (f ∘ (T.join U).go) 0 (d+e) (B+C) := by
  obtain ⟨w,hb,hw⟩ := h
  obtain ⟨v,hc,hv⟩ := h'
  let c := fun x => if x ≤ d then w x else w d + (v (x-d) - v 0)
  refine ⟨c,?_,?_⟩
  · unfold c
    rw [if_pos T.nonneg]
    split
    next h =>
      have h0 : e = 0 := by linarith [U.nonneg]
      subst e
      simp only [add_zero];linarith
    rw [add_sub_cancel_left]
    linarith
  intro s t hs hst ht
  simp only [c,Function.comp_apply,Journey.join]
  by_cases h : t ≤ d
  · rw [if_pos h,if_pos (hst.trans h),if_pos h,if_pos (hst.trans h)]
    exact hw s t hs hst h
  rw [if_neg h,if_neg h]
  by_cases h' : s ≤ d
  · rw [if_pos h',if_pos h']
    obtain ⟨h1,h2⟩ := hw s d hs h' le_rfl
    obtain ⟨h3,h4⟩ := hv 0 (t-d) le_rfl (by linarith) (by linarith)
    simp only [Function.comp_apply,T.stop,U.start] at h2 h4
    constructor <;> linarith
  rw [if_neg h',if_neg h']
  obtain ⟨h1,h2⟩ := hv (s-d) (t-d) (by linarith) (by linarith) (by linarith)
  simp only [Function.comp_apply] at h2
  constructor <;> linarith

/-- On a straight unit segment the endpoint correction divides total variation
    between ascent and descent. -/
theorem connector {γ : ℝ → Plane} (hc : SlopeCap f L)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frame)
    (hs : ∀ s t, euclidean.step (γ s) (γ t) ≤ |s-t|) :
    Account (f ∘ γ) 0 1 ((L+f (γ 0)-f (γ 1))/2) := by
  refine ⟨fun t => (L*t-f (γ t))/2,by dsimp; linarith,?_⟩
  intro s t ha hst hb
  have h := (hc.2 _ (hi s ⟨ha,hst.trans hb⟩) _ (hi t ⟨ha.trans hst,hb⟩)).trans
    (mul_le_mul_of_nonneg_left (hs s t) hc.1)
  rw [abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr hst),abs_le] at h
  simp only [Function.comp_apply]
  constructor <;> linarith [h.1,h.2]

theorem free {γ : ℝ → Plane} (hf : Admissible f)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frame)
    (hr : ∀ t, γ t ∉ Sard.inner) :
    Account (f ∘ γ) 0 1 0 := by
  refine ⟨fun _ => 0,by simp,?_⟩
  intro s t ha hst hb
  simp only [Function.comp_apply,hf.rim _ (hi s ⟨ha,hst.trans hb⟩) (hr s),
    hf.rim _ (hi t ⟨ha.trans hst,hb⟩) (hr t),sub_self,le_refl,and_self]

def a₁ (t : ℝ) : Plane := (-1-t,-1)
def a₂ (t : ℝ) : Plane := (-2,-1+3*t)
def a₃ (t : ℝ) : Plane := (-2+3*t,2)
def a₄ (t : ℝ) : Plane := (1,2-t)

theorem in₁ (t) (ht : t ∈ Icc (0:ℝ) 1) : a₁ t ∈ frame := by
  rw [← square_eq]
  change -1-t ∈ strip ∧ (-1:ℝ) ∈ strip
  exact ⟨⟨by linarith [ht.2],by linarith [ht.1]⟩,by norm_num [strip]⟩

theorem in₂ (t) (ht : t ∈ Icc (0:ℝ) 1) : a₂ t ∈ frame := by
  rw [← square_eq]
  change (-2:ℝ) ∈ strip ∧ -1+3*t ∈ strip
  exact ⟨by norm_num [strip],by linarith [ht.1],by linarith [ht.2]⟩

theorem in₃ (t) (ht : t ∈ Icc (0:ℝ) 1) : a₃ t ∈ frame := by
  rw [← square_eq]
  change -2+3*t ∈ strip ∧ (2:ℝ) ∈ strip
  exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by norm_num [strip]⟩

theorem in₄ (t) (ht : t ∈ Icc (0:ℝ) 1) : a₄ t ∈ frame := by
  rw [← square_eq]
  change (1:ℝ) ∈ strip ∧ 2-t ∈ strip
  exact ⟨by norm_num [strip],by linarith [ht.2],by linarith [ht.1]⟩

theorem speed₁ (N : Ruler) (s t : ℝ) : N.step (a₁ s) (a₁ t) ≤ |s-t| := by
  simp only [a₁,Ruler.step,sub_self,N.axis,sub_sub_sub_cancel_left,abs_sub_comm t s,le_refl]

theorem speed₂ (N : Ruler) (s t : ℝ) : N.step (a₂ s) (a₂ t) ≤ 3*|s-t| := by
  simp only [a₂,Ruler.step,sub_self,N.straight,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  norm_num

theorem speed₃ (N : Ruler) (s t : ℝ) : N.step (a₃ s) (a₃ t) ≤ 3*|s-t| := by
  simp only [a₃,Ruler.step,sub_self,N.axis,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  norm_num

theorem speed₄ (N : Ruler) (s t : ℝ) : N.step (a₄ s) (a₄ t) ≤ |s-t| := by
  simp only [a₄,Ruler.step,sub_self,N.straight,sub_sub_sub_cancel_left,abs_sub_comm t s,le_refl]

theorem on₂ (t) : a₂ t ∉ Sard.inner := fun h => lt_irrefl _ h.1.1
theorem on₃ (t) : a₃ t ∉ Sard.inner := fun h => lt_irrefl _ h.2.2

/-- The same route can reuse a finer estimate for its first segment. -/
def Invoice (N : Ruler) (d : ℝ) :=
  ∃ T : Journey N P Q d, ∀ f L b, Admissible f → SlopeCap f L →
    Account (f ∘ a₁) 0 1 b → Account (f ∘ T.go) 0 d (b+(L-800)/2)

theorem assemble (N : Ruler) : Invoice N 8 := by
  obtain ⟨A,hA⟩ := Landscape.fixed_segment (N:=N) (by norm_num : (0:ℝ)<1) in₁
    (by simpa using speed₁ N) (by norm_num [a₁,P] : a₁ 0 = P)
    (by norm_num [a₁] : a₁ 1 = (-2,-1))
  obtain ⟨B,hB⟩ := Landscape.fixed_segment (N:=N) (by norm_num : (0:ℝ)<3) in₂
    (speed₂ N) (by norm_num [a₂] : a₂ 0 = (-2,-1)) (by norm_num [a₂] : a₂ 1 = (-2,2))
  obtain ⟨C,hC⟩ := Landscape.fixed_segment (N:=N) (by norm_num : (0:ℝ)<3) in₃
    (speed₃ N) (by norm_num [a₃] : a₃ 0 = (-2,2)) (by norm_num [a₃] : a₃ 1 = (1,2))
  obtain ⟨D,hD⟩ := Landscape.fixed_segment (N:=N) (by norm_num : (0:ℝ)<1) in₄
    (by simpa using speed₄ N) (by norm_num [a₄] : a₄ 0 = (1,2))
    (by norm_num [a₄,Q] : a₄ 1 = Q)
  suffices h : Invoice N (1+3+3+1) by
    rw [show (1:ℝ)+3+3+1 = 8 by norm_num] at h
    exact h
  refine ⟨((A.join B).join C).join D,?_⟩
  intro f L b hf hc bill
  have hh := combine (combine (combine (hA f b bill)
    (hB f _ (free hf in₂ on₂))) (hC f _ (free hf in₃ on₃)))
    (hD f _ (connector hc in₄ (speed₄ euclidean)))
  have h3 : f (a₄ 0) = 0 := by
    rw [show a₄ 0 = a₃ 1 by norm_num [a₃,a₄]]
    exact hf.rim _ (in₃ _ (by simp)) (on₃ _)
  have h4 : f (a₄ 1) = 800 := by rw [show a₄ 1 = (1,1) by norm_num [a₄]];exact hf.right
  rw [h3,h4,add_zero,add_zero,add_zero] at hh
  exact hh

theorem first_endpoints (hf : Admissible f) : f (a₁ 0) = 800 ∧ f (a₁ 1) = 0 := by
  constructor
  · rw [show a₁ 0 = (-1,-1) by norm_num [a₁]];exact hf.left
  rw [show a₁ 1 = a₂ 0 by norm_num [a₁,a₂]]
  exact hf.rim _ (in₂ _ (by simp)) (on₂ _)

/-- Even the slope cap need not be known when choosing this particular walk. -/
theorem rim_route (N : Ruler) : ∃ T : Journey N P Q 8,
    ∀ f L, Admissible f → SlopeCap f L → Account (f ∘ T.go) 0 8 L := by
  obtain ⟨T,hT⟩ := assemble N
  refine ⟨T,?_⟩
  intro f L hf hc
  have hh := hT f L _ hf hc (connector hc in₁ (speed₁ euclidean))
  obtain ⟨h1,h2⟩ := first_endpoints hf
  rw [h1,h2,show (L+800-0)/2+(L-800)/2 = L by ring] at hh
  exact hh

end Grooves
