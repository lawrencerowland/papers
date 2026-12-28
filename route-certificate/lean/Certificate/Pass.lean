import Certificate.Local

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate.Sample

variable {ε δ x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


local notation "S" => Real.smoothTransition

open Detours.Descent (fits fits_iff)


theorem west_row (he : Small a δ ε) (hx : |x| ≤ 1.6) :
    hill a δ ε (x,-1) = top (-1) x := by
  rw [hill,below he x (by norm_num : (-1:ℝ) ≤ 0)]
  exact Gate.west_row 0 hx

theorem east_row (he : Small a δ ε) (hx : |x| ≤ 1.6) :
    hill a δ ε (x,1) = top 1 x := by
  rw [hill,above he x (by linarith [he.cap] : 2*a ≤ 1)]
  exact Gate.east_row 0 hx

theorem pass_point (he : Small a δ ε) : hill a δ ε (1.5,0) = 400 := by
  rw [hill,below he _ le_rfl]
  exact Gate.pass_point 0

theorem approach (he : Small a δ ε) :
    Can (hill a δ ε) P (1.5,-1) 2.5 (800-top (-1) 1.5) := by
  have h := leg (γ:=fun t => (t,-1)) (f:=hill a δ ε) (B:=800-top (-1) 1.5)
    (by norm_num : (-1:ℝ) ≤ 1.5)
    (by
      intro t ht
      exact on_frame ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by norm_num [strip]))
    (by intro s t hst;simp [span,abs_of_nonpos (sub_nonpos.mpr hst)])
    (by
      right
      intro s hs t ht hst
      rw [Function.comp_apply,Function.comp_apply,
        west_row he (by exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩ : |t| ≤ 1.6),
        west_row he (by exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩ : |s| ≤ 1.6)]
      unfold top
      nlinarith [hs.1])
    (by norm_num [top])
    (by rw [west he,west_row he (by norm_num : |(1.5:ℝ)| ≤ 1.6)])
  rwa [show (1.5:ℝ) - -1 = 2.5 by norm_num] at h

theorem first_drop (he : Small a δ ε) :
    Can (hill a δ ε) (1.5,-1) (1.5,0) 1 (top (-1) 1.5-400) := by
  have h := leg (γ:=fun t => (1.5,t)) (f:=hill a δ ε) (B:=top (-1) 1.5-400)
    (by norm_num : (-1:ℝ) ≤ 0)
    (by
      intro t ht
      exact on_frame (by norm_num [strip]) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (by intro s t hst;simp [span,abs_of_nonpos (sub_nonpos.mpr hst)])
    (by
      right
      intro s hs t ht hst
      simp only [Function.comp_apply,hill,below he _ (show t ≤ 0 from ht.2),
        below he _ (show s ≤ 0 from hs.2),edge_one (by norm_num : |(1.5:ℝ)| ≤ 1.6),one_mul]
      exact (south_down (by norm_num : (0:ℝ) ∈ Icc 0 1)
        (by norm_num [strip] : (1.5:ℝ) ∈ strip)).antitoneOn hs ht hst)
    (by norm_num [top])
    (by rw [west_row he (by norm_num : |(1.5:ℝ)| ≤ 1.6),pass_point he])
  simpa only [zero_sub,neg_neg] using h

theorem rise (he : Small a δ ε) : Can (hill a δ ε) (1.5,0) (1.5,1) 1 0 := by
  have h := leg (γ:=fun t => (1.5,t)) (f:=hill a δ ε) (B:=0) zero_le_one
    (by
      intro t ht
      exact on_frame (by norm_num [strip]) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (by intro s t hst;simp [span,abs_of_nonpos (sub_nonpos.mpr hst)])
    (by
      left
      simpa only [Function.comp_def,hill,edge_one (by norm_num : |(1.5:ℝ)| ≤ 1.6),one_mul]
        using gate_increases he)
    le_rfl (by rw [pass_point he,east_row he (by norm_num : |(1.5:ℝ)| ≤ 1.6)];norm_num [top])
  simpa only [sub_zero] using h

theorem home (he : Small a δ ε) : Can (hill a δ ε) (1.5,1) Q 0.5 0 := by
  have hm : MonotoneOn (hill a δ ε ∘ (fun t => (-t,1))) (Icc (-1.5:ℝ) (-1)) := by
    intro s hs t ht hst
    rw [Function.comp_apply,Function.comp_apply,
      east_row he (abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩ : |-t| ≤ 1.6),
      east_row he (abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩ : |-s| ≤ 1.6)]
    unfold top
    nlinarith [ht.2]
  have h := leg (γ:=fun t => (-t,1)) (f:=hill a δ ε) (B:=0)
    (by norm_num : (-1.5:ℝ) ≤ -1)
    (by intro t ht;exact on_frame ⟨by linarith [ht.2],by linarith [ht.1]⟩ (by norm_num [strip]))
    (by intro s t hst; simp [span];rw [abs_of_nonneg (by linarith : 0 ≤ -s+t)];linarith)
    (Or.inl hm) le_rfl
    (sub_nonpos.mpr (hm (by norm_num) (by norm_num) (by norm_num)))
  simpa only [neg_neg,Q,show (-1:ℝ)- -1.5=0.5 by norm_num] using h

theorem aisle (he : Small a δ ε) : fits (hill a δ ε) 5 400 := by
  have h := (((approach he).join (first_drop he)).join (rise he)).join (home he)
  apply fits_iff.mpr
  convert h using 1 <;> ring


theorem pass (he : Small a δ ε) : bestPass (hill a δ ε) = 400 := by
  apply Climb.pass_eq (admissible he) _ (aisle he)
  intro x
  rw [hill,below he x le_rfl,(rows 0 x).2.2.1]
  have hs := sill_range (by norm_num : (0:ℝ) ∈ Icc 0 1) x
  exact (mul_le_of_le_one_left (by linarith [hs.1] : 0 ≤ sill 0 x) (edge_le x)).trans hs.2

theorem map_properties (he : Small a δ ε) (n : ℕ) :
    Admissible (mapHill n a δ ε) ∧ bestPass (mapHill n a δ ε) = 400 ∧
      ∀ N, ∃ d, fitsR N (mapHill n a δ ε) d 400 := by
  refine ⟨(wind n).admissible (admissible he),?_,
    fun N => finite_transfer (wind n) (from_coord N (aisle he))⟩
  rw [bestPass,mapHill,floors_invariant]
  exact pass he

end Route.Gate.Sample
