import Landscape.Gates

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route Route.Gate
open Detours.Descent (Account)
namespace Landscape

variable {N : Ruler} {d b r e : ℝ} {f g : Plane → ℝ}

/-- Reparametrise a single specified path, so the same witness can be
    used simultaneously on every surface. -/
theorem fixed_segment {p q : Plane} {γ : ℝ → Plane} (hd : 0 < d)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frame)
    (hs : ∀ s t, N.step (γ s) (γ t) ≤ d * |s-t|)
    (hp : γ 0 = p) (hq : γ 1 = q) :
    ∃ T : Journey N p q d, ∀ (f : Plane → ℝ) (b : ℝ),
      Account (f ∘ γ) 0 1 b → Account (f ∘ T.go) 0 d b := by
  let w (x : ℝ) : ℝ := projIcc 0 1 zero_le_one (x/d)
  have hu (t) : w t ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one (t/d)).property
  have hm : Monotone w := fun s t h =>
    monotone_projIcc zero_le_one (div_le_div_of_nonneg_right h hd.le)
  refine ⟨⟨γ ∘ w,hd.le,?_,?_,fun t => hi _ (hu t),?_⟩,
    fun _ _ h => h.pull hd.le (fun x _ => hu x) (hm.monotoneOn _)⟩
  · simpa [Function.comp_apply,w,projIcc] using hp
  · simpa [Function.comp_apply,w,projIcc,div_self hd.ne'] using hq
  intro s t hst
  have hw := (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul (s/d) (t/d)
  rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,
    abs_of_pos hd,abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr hst)] at hw
  exact (hs (w s) (w t)).trans ((mul_le_mul_of_nonneg_left hw hd.le).trans_eq
    (mul_div_cancel₀ _ hd.ne'))

theorem diag_level {t : ℝ} (h : t ∈ Icc (-1:ℝ) 1) :
    east (t,t) = profile 0 |t| := by
  have e : terrain 0 0 (t,t) = east (t,t) := by
    rw [terrain,Function.comp_apply,fixed_diagonal 0 h.2]; rfl
  rw [← e]
  rcases le_total t 0 with ht|ht
  · rw [abs_of_nonpos ht,diag_down 0 0 ⟨h.1,ht⟩]
  rw [abs_of_nonneg ht,diag_up 0 0 ⟨ht,h.2⟩]

def line (t : ℝ) : Plane := (2*t-1,2*t-1)

theorem line_charge {f : Plane → ℝ}
    (eq : ∀ t ∈ Icc (-1:ℝ) 1, f (t,t) = profile 0 |t|) :
    Account (f ∘ line) 0 1 412 := by
  let A (t : ℝ) := profile 0 (max (1-2*t) 0)
  let B (t : ℝ) := profile 0 (max (2*t-1) 0)
  have key (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (f ∘ line) t = A t + B t - profile 0 0 := by
    change f (2*t-1,2*t-1) = _
    rw [eq _ ⟨by linarith [ht.1],by linarith [ht.2]⟩]
    unfold A B
    rcases le_total (2*t-1) 0 with k|k
    · rw [max_eq_right k,max_eq_left (show 0 ≤ 1-2*t by linarith),
        abs_of_nonpos k,neg_sub,add_sub_cancel_right]
    rw [max_eq_left k,max_eq_right (show 1-2*t ≤ 0 by linarith),abs_of_nonneg k]
    ring
  refine ⟨fun t => -A t,?_,?_⟩
  · norm_num [A,Gate.profile,Climb.top,smoothTransition.one_of_one_le,smoothTransition.zero_of_nonpos]
  intro s t hs hst ht
  have ha : A t ≤ A s := by
    apply profile_inc zero_mem
    · exact ⟨le_max_right _ _,max_le (by linarith) zero_le_one⟩
    · exact ⟨le_max_right _ _,max_le (by linarith) zero_le_one⟩
    exact max_le_max (by linarith) le_rfl
  have hb : B s ≤ B t := by
    apply profile_inc zero_mem
    · exact ⟨le_max_right _ _,max_le (by linarith) zero_le_one⟩
    · exact ⟨le_max_right _ _,max_le (by linarith) zero_le_one⟩
    exact max_le_max (by linarith) le_rfl
  rw [key s ⟨hs,hst.trans ht⟩,key t ⟨hs.trans hst,ht⟩]
  exact ⟨neg_le_neg ha,by linarith⟩

theorem same_line (N : Ruler) :
    ∃ T : Journey N P Q (2*N.diag),
      Account (east ∘ T.go) 0 (2*N.diag) 412 ∧
      Account (west ∘ T.go) 0 (2*N.diag) 412 := by
  have hi (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : line t ∈ frame := by
    have ok : 2*t-1 ∈ strip := ⟨by linarith [h.1],by linarith [h.2]⟩
    exact on_frame ok ok
  have hs (s t : ℝ) : N.step (line s) (line t) ≤ (2*N.diag)*|s-t| := by
    change N.norm (2*s-1-(2*t-1)) (2*s-1-(2*t-1)) ≤ _
    rw [N.along,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_of_eq (by ring)
  obtain ⟨T,hT⟩ := fixed_segment (p:=P) (q:=Q) (by linarith [N.diag_range.1] : 0 < 2*N.diag) hi hs
    (by norm_num [line,P]) (by norm_num [line,Q])
  refine ⟨T,hT _ _ (line_charge (fun _ h => diag_level h)),hT _ _ (line_charge ?_)⟩
  intro t h
  change east (-t,-t) = _
  rw [diag_level (show -t ∈ Icc (-1:ℝ) 1 from ⟨by linarith [h.2],by linarith [h.1]⟩),abs_neg]

end Landscape
