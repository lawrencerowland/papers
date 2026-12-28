import Certificate.Summits

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}

open Detours.Descent (fits fits_iff)

theorem west_row (ε : ℝ) (hx : |x| ≤ 1.6) :
    base ε (x,-1) = top (-1) x := by
  simp only [base,(rows ε x).2.1,edge_one hx,one_mul]

theorem east_row (ε : ℝ) (hx : |x| ≤ 1.6) :
    base ε (x,1) = top 1 x := by
  simp only [base,(rows ε x).2.2.2.1,edge_one hx,one_mul]

theorem pass_point (ε : ℝ) : base ε (1.5,0) = 400 := by
  rw [row_mid,sill_centre,edge_one (by norm_num),one_mul]

theorem approach (ε : ℝ) :
    Can (base ε) P (1.5,-1) 2.5 (800-top (-1) 1.5) := by
  have h := leg (γ:=fun t => (t,-1)) (f:=base ε) (B:=800-top (-1) 1.5)
    (by norm_num : (-1:ℝ) ≤ 1.5)
    (by
      intro t ht
      exact on_frame ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by norm_num [strip]))
    (by intro s t hst;simp [span,abs_of_nonpos (sub_nonpos.mpr hst)])
    (by
      right
      intro s hs t ht hst
      rw [Function.comp_apply,Function.comp_apply,
        west_row ε (by exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩ : |t| ≤ 1.6),
        west_row ε (by exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩ : |s| ≤ 1.6)]
      unfold top
      nlinarith [hs.1])
    (by norm_num [top])
    (by rw [left,west_row ε (by norm_num : |(1.5:ℝ)| ≤ 1.6)])
  rwa [show (1.5:ℝ) - -1 = 2.5 by norm_num] at h

theorem first_drop (he : ε ∈ Icc (0:ℝ) 1) :
    Can (base ε) (1.5,-1) (1.5,0) 1 (top (-1) 1.5-400) := by
  have h := leg (γ:=fun t => (1.5,t)) (f:=base ε) (B:=top (-1) 1.5-400)
    (by norm_num : (-1:ℝ) ≤ 0)
    (by
      intro t ht
      exact on_frame (by norm_num [strip]) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (by intro s t hst;simp [span,abs_of_nonpos (sub_nonpos.mpr hst)])
    (by
      right
      simpa only [Function.comp_def,base,edge_one (by norm_num : |(1.5:ℝ)| ≤ 1.6),one_mul]
        using (south_down he (by norm_num [strip] : (1.5:ℝ) ∈ strip)).antitoneOn)
    (by norm_num [top])
    (by rw [west_row ε (by norm_num : |(1.5:ℝ)| ≤ 1.6),pass_point])
  simpa only [zero_sub,neg_neg] using h

theorem rise (he : ε ∈ Icc (0:ℝ) 1) : Can (base ε) (1.5,0) (1.5,1) 1 0 := by
  have h := leg (γ:=fun t => (1.5,t)) (f:=base ε) (B:=0) zero_le_one
    (by
      intro t ht
      exact on_frame (by norm_num [strip]) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (by intro s t hst;simp [span,abs_of_nonpos (sub_nonpos.mpr hst)])
    (by
      left
      simpa only [Function.comp_def,base,edge_one (by norm_num : |(1.5:ℝ)| ≤ 1.6),one_mul]
        using (north_up he (by norm_num [strip] : (1.5:ℝ) ∈ strip)).monotoneOn)
    le_rfl (by rw [pass_point,east_row ε (by norm_num : |(1.5:ℝ)| ≤ 1.6)];norm_num [top])
  simpa only [sub_zero] using h

theorem home (ε : ℝ) : Can (base ε) (1.5,1) Q 0.5 0 := by
  have hm : MonotoneOn (base ε ∘ (fun t => (-t,1))) (Icc (-1.5:ℝ) (-1)) := by
    intro s hs t ht hst
    rw [Function.comp_apply,Function.comp_apply,
      east_row ε (abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩ : |-t| ≤ 1.6),
      east_row ε (abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩ : |-s| ≤ 1.6)]
    unfold top
    nlinarith [ht.2]
  have h := leg (γ:=fun t => (-t,1)) (f:=base ε) (B:=0)
    (by norm_num : (-1.5:ℝ) ≤ -1)
    (by intro t ht;exact on_frame ⟨by linarith [ht.2],by linarith [ht.1]⟩ (by norm_num [strip]))
    (by intro s t hst; simp [span];rw [abs_of_nonneg (by linarith : 0 ≤ -s+t)];linarith)
    (Or.inl hm) le_rfl
    (sub_nonpos.mpr (hm (by norm_num) (by norm_num) (by norm_num)))
  simpa only [neg_neg,Q,show (-1:ℝ)- -1.5=0.5 by norm_num] using h

theorem aisle (he : ε ∈ Icc (0:ℝ) 1) : fits (base ε) 5 400 := by
  have h := (((approach ε).join (first_drop he)).join (rise he)).join (home ε)
  apply fits_iff.mpr
  convert h using 1 <;> ring

theorem pass (he : ε ∈ Icc (0:ℝ) 1) : bestPass (base ε) = 400 := by
  apply Climb.pass_eq (base_admissible he) _ (aisle he)
  intro x
  rw [row_mid]
  have hs := sill_range he x
  exact (mul_le_of_le_one_left (by linarith [hs.1] : 0 ≤ sill ε x) (edge_le x)).trans hs.2

end Route.Gate
