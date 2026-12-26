import Water.SideRows

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! A profile along any dry walk is enough. Near the exit from
the joining line, equal dry heights for two different bump centres
force a visit to their exact midpoint. These midpoints cannot all
be followed by a continuous walker. -/

theorem mirror (A B : RowLaw) (hy : y ∈ Ioc (0:ℝ) (1/128))
    (hx : 400 ≤ A.bank (x,y)) (he : A.bank (x,y) = B.bank (x,y)) :
    A.centre y ≠ B.centre y → 2*x = A.centre y + B.centre y := by
  intro hd
  have hl : y ∈ Ioc (0:ℝ) 2 := ⟨hy.1,by linarith [hy.2]⟩
  have ha : |x-A.centre y| < 1/16 := by rw [← A.row];exact trap hl hx
  have hb : |x-B.centre y| < 1/16 := by rw [← B.row];exact trap hl (hx.trans_eq he)
  have hl' := small A (show y ≤ 1/64 by linarith [hy.2])
  have hxt : |x| ≤ 8/5 := by linarith [abs_sub_abs_le_abs_sub x (A.centre y)]
  have hw := extra_pos (show y ∈ Ioo (0:ℝ) 2 from ⟨hy.1,by linarith [hy.2]⟩)
  rw [RowLaw.bank,RowLaw.bank,right_side _ _ hy.1.le,right_side _ _ hy.1.le,
    taper_full hxt,one_mul,one_mul,A.row,B.row] at he
  have he' := mul_left_cancel₀ hw.ne' (add_left_cancel he)
  have near (z : ℝ) (h : |z| < 1/16) : 1-256*z^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by nlinarith [sq_abs z,abs_nonneg z],by nlinarith⟩
  have hq := step_strict.injOn (near _ ha) (near _ hb) he'
  have hf : (A.centre y-B.centre y)*(2*x-(A.centre y+B.centre y)) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hd))

variable {P : ℝ → ℝ}

theorem continuity_forces (h : changes u v)
    (hl : Tendsto P atTop (𝓝 c))
    (he : ∀ᶠ k in atTop, unequal u v k → 2*P k = total u v k) : c = 0 := by
  rcases lt_trichotomy c 0 with hc|hc|hc
  · obtain ⟨M,hM⟩ := eventually_atTop.mp (he.and (hl.eventually (gt_mem_nhds hc)))
    obtain ⟨k,hk,hd,hs⟩ := (h M).1
    obtain ⟨hj,ha⟩ := hM k hk.le
    change P k < 0 at ha
    linarith [hj hd]
  · exact hc
  · obtain ⟨M,hM⟩ := eventually_atTop.mp (he.and (hl.eventually (lt_mem_nhds hc)))
    obtain ⟨k,hk,hd,hs⟩ := (h M).2
    obtain ⟨hj,ha⟩ := hM k hk.le
    change 0 < P k at ha
    linarith [hj hd]

theorem near_zero (h : separates u v)
    (hl : Tendsto P atTop (𝓝 0))
    (he : ∀ᶠ k in atTop, unequal u v k → 2*P k = total u v k) : False := by
  obtain ⟨e,hp,hw⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (he.and (Metric.tendsto_nhds.mp hl _ (lt_min hp (by norm_num : (0:ℝ)<1/8))))
  obtain ⟨k,hk,h₁,hd⟩ := hw M
  obtain ⟨hx,hy⟩ := hM k hk.le
  rw [Real.dist_eq,sub_zero,lt_min_iff] at hy
  apply hd _ hy.1
  rw [height_near _ h₁ hy.2.le,height_near _ h₁ hy.2.le]
  by_cases hn : location u k⁻¹ = location v k⁻¹
  · rw [hn]
  have heq : 2*P k = location u k⁻¹ + location v k⁻¹ := hx hn
  have hd' : P k-location u k⁻¹ = -(P k-location v k⁻¹) := by linarith
  rw [hd',bump,bump,neg_sq]

theorem no_limit (hu : u ∈ Icc (97:ℝ) 100) (hv : v ∈ Icc (97:ℝ) 100)
    (hl : Tendsto P atTop (𝓝 c))
    (he : ∀ᶠ k in atTop, unequal u v k → 2*P k = total u v k) : u = v := by
  have ordered (U V : ℝ) (hU : U ∈ Icc (97:ℝ) 100) (hV : V ∈ Icc (97:ℝ) 100)
      (h : U < V) (hh : ∀ᶠ k in atTop, unequal U V k → 2*P k = total U V k) :
      False := by
    have hz := continuity_forces (both_signs hU hV h) hl hh
    rw [hz] at hl
    exact near_zero (different hU hV h) hl hh
  rcases lt_trichotomy u v with h|h|h
  · exact (ordered u v hu hv h he).elim
  · exact h
  · refine (ordered v u hv hu h ?_).elim
    filter_upwards [he] with k hk hn
    rw [hk (Ne.symm hn),total,total,add_comm]

end Water.Track
