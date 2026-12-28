import Landscape.Valley

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
namespace Landscape.Many


variable {d e b B C : ℝ} {p q z : Plane} {f : Plane → ℝ}
variable {A D : Valley → ℝ}

/-- Witness-preserving version of 'Climb.Map.legible.join'. -/
theorem join_bill {T : Journey coordinate p q d} {U : Journey coordinate q z e}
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



def Leg (p q : Plane) (d : ℝ) (A : Valley → ℝ) :=
  ∃ T : Journey coordinate p q d, ∀ V : Valley, Account (base V ∘ T.go) 0 d (A V)

theorem Leg.join (h : Leg p q d A) (h' : Leg q z e D) :
    Leg p z (d+e) (fun V => A V + D V) := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨U,hU⟩ := h'
  exact ⟨T.join U,fun V => join_bill (hT V) (hU V)⟩

theorem segment_all {γ : ℝ → Plane} (hd : 0 < d)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frame)
    (hs : ∀ s t, coordinate.step (γ s) (γ t) ≤ d * |s-t|)
    (hp : γ 0 = p) (hq : γ 1 = q)
    (hb : ∀ V, Account (base V ∘ γ) 0 1 (A V)) :
    Leg p q d A := by
  obtain ⟨T,hT⟩ := fixed_segment hd hi hs hp hq
  exact ⟨T,fun V => hT _ _ (hb V)⟩

theorem down_bill {g : ℝ → ℝ} (hg : AntitoneOn g (Icc (0:ℝ) 1)) (hb : g 0 - g 1 ≤ b) :
    Account g 0 1 b := by
  refine ⟨fun t => -g t,by simpa only [neg_sub_neg] using hb,?_⟩
  intro s t hs hst ht
  refine ⟨neg_le_neg (hg ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst),?_⟩
  linarith

theorem up_bill {g : ℝ → ℝ} (hg : MonotoneOn g (Icc (0:ℝ) 1)) :
    Account g 0 1 0 := by
  refine ⟨fun _ => 0,by norm_num,?_⟩
  intro s t hs hst ht
  have h := hg ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst
  exact ⟨le_rfl,by linarith⟩

variable {x : ℝ}

theorem near_edge (hx : x ∈ Icc (-1.6:ℝ) 1.6) : edge x = 1 :=
  edge_one (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)

theorem in_strip (hx : x ∈ Icc (-1.6:ℝ) 1.6) : x ∈ strip :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem middle_in (hx : x ∈ Icc (-1.6:ℝ) 1.6) :
    Leg (x,-1) (x,0) 1 (fun V => top (-1) x - V.height x) := by
  apply segment_all (γ:=fun t => (x,t-1)) zero_lt_one
  · intro t h
    exact on_frame (in_strip hx) ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro s t
    simp [Ruler.step,coordinate]
  · simp
  · simp
  intro V
  apply down_bill
  · intro s hs t ht hst
    simp only [Function.comp_apply,base,near_edge hx,one_mul]
    exact (south_down V (in_strip hx)).antitoneOn
      ⟨by linarith [hs.1],by linarith [hs.2]⟩ ⟨by linarith [ht.1],by linarith [ht.2]⟩
      (by linarith)
  simp only [Function.comp_apply,zero_sub,sub_self,base,near_edge hx,one_mul,
    (rows V x).2.1,(rows V x).2.2.1,le_refl]

theorem middle_out (hx : x ∈ Icc (-1.6:ℝ) 1.6) :
    Leg (x,0) (x,1) 1 (fun _ => 0) := by
  apply segment_all (γ:=fun t => (x,t)) zero_lt_one
  · intro t h
    exact on_frame (in_strip hx) ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro s t
    simp [Ruler.step,coordinate]
  · rfl
  · rfl
  intro V
  apply up_bill
  intro s hs t ht hst
  simp only [Function.comp_apply,base,near_edge hx,one_mul]
  exact (north_up V (in_strip hx)).monotoneOn hs ht hst

theorem zero_leg (p : Plane) (hp : p ∈ frame) : Leg p p 0 (fun _ => 0) := by
  let T : Journey coordinate p p 0 :=
    { go := fun _ => p
      nonneg := le_rfl
      start := rfl
      stop := rfl
      inside := fun _ => hp
      speed := fun s t h => by simpa [Ruler.step,coordinate] using sub_nonneg.mpr h }
  refine ⟨T,fun V => ⟨fun _ => 0, by simp, ?_⟩⟩
  intro s t _ _ _
  simp [T]

theorem cross_in (hx : x ∈ Icc (-1.6:ℝ) 1.6) :
    Leg P (x,-1) |x+1| (fun _ => 800-top (-1) x) := by
  let a (s : ℝ) := (x+1)*s-1
  by_cases he : x = -1
  · subst x
    simpa [P,top] using zero_leg P (by norm_num [P,frame])
  have h : 0 < |x+1| := abs_pos.mpr (by intro ht;apply he;linarith)
  have ha (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : a s ∈ Icc (-1.6:ℝ) 1.6 := by
    unfold a
    constructor <;> nlinarith [hs.1,hs.2,hx.1,hx.2,
      mul_nonneg (sub_nonneg.mpr hx.1) hs.1,
      mul_nonneg (sub_nonneg.mpr hx.2) hs.1]
  apply segment_all (γ:=fun s => (a s,-1)) h
  · intro t ht
    exact on_frame ⟨by linarith [(ha t ht).1],by linarith [(ha t ht).2]⟩ (by norm_num [strip])
  · intro s t
    change |a s-a t| + |(-1:ℝ)- -1| ≤ _
    simp only [a,sub_sub_sub_cancel_right,← mul_sub,abs_mul,
      sub_self,abs_zero,add_zero,le_refl]
  · simp [P,a]
  · simp [a]
  intro V
  have row (s) (hs : s ∈ Icc (0:ℝ) 1) : base V (a s,-1) = 800 - 0.001*((x+1)*s)^2 := by
    have he := edge_one (abs_le.mpr ⟨by linarith [(ha s hs).1],by linarith [(ha s hs).2]⟩ :
      |a s| ≤ 1.6)
    simp only [base,he,one_mul,(rows V (a s)).2.1]
    unfold top a
    ring
  apply down_bill
  · intro s hs t ht hst
    simp only [Function.comp_apply,row s hs,row t ht]
    have st := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hst 2) (sq_nonneg (x+1))
    simp only [mul_pow]
    linarith
  simp only [Function.comp_apply,row 0 (by norm_num),row 1 (by norm_num)]
  exact le_of_eq (by unfold top; ring)

theorem cross_out (hx : x ∈ Icc (-1.6:ℝ) 1.6) :
    Leg (x,1) Q |1-x| (fun _ => 0) := by
  let a (s : ℝ) := x+(1-x)*s
  by_cases he : x = 1
  · subst x
    simpa [Q] using zero_leg Q (by norm_num [Q,frame])
  have h : 0 < |1-x| := abs_pos.mpr (by intro ht;apply he;linarith)
  have ha (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : a s ∈ Icc (-1.6:ℝ) 1.6 := by
    unfold a
    constructor <;> nlinarith [hs.1,hs.2,hx.1,hx.2,
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hs.2),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hs.2)]
  apply segment_all (γ:=fun s => (a s,1)) h
  · intro t ht
    exact on_frame ⟨by linarith [(ha t ht).1],by linarith [(ha t ht).2]⟩ (by norm_num [strip])
  · intro s t
    change |a s-a t| + |(1:ℝ)-1| ≤ _
    simp only [a,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      sub_self,abs_zero,add_zero,le_refl]
  · simp [a]
  · simp [Q,a,add_sub_cancel]
  intro V
  have row (s) (hs : s ∈ Icc (0:ℝ) 1) : base V (a s,1) = 800 - 0.001*((x-1)*(1-s))^2 := by
    have he := edge_one (abs_le.mpr ⟨by linarith [(ha s hs).1],by linarith [(ha s hs).2]⟩ :
      |a s| ≤ 1.6)
    simp only [base,he,one_mul,(rows V (a s)).2.2.2.1]
    unfold top a;ring
  apply up_bill
  intro s hs t ht hst
  simp only [Function.comp_apply,row s hs,row t ht]
  have st := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ht.2)
    (sub_le_sub_left hst 1) 2) (sq_nonneg (x-1))
  simp only [mul_pow]
  linarith

theorem via (hx : x ∈ Ioo (-1:ℝ) 1) :
    Leg P Q 4 (fun V => 800 - V.height x) := by
  have hw : x ∈ Icc (-1.6:ℝ) 1.6 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h := (((cross_in hw).join (middle_in hw)).join (middle_out hw)).join (cross_out hw)
  convert h using 1
  · rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x+1),abs_of_nonneg (by linarith [hx.2] : 0 ≤ 1-x)];ring
  ext V; ring

end Landscape.Many
