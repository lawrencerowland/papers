import MountainPasses.Ridge.Model.Sweep

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

theorem cap_d (u x : ℝ) : HasDerivAt (cap u) (-2*base*(x-u)) x := by
  convert ((((hasDerivAt_id' x).sub_const u).pow 2).const_mul base).const_sub 1 using 1
  ring

theorem pit_d (u v x : ℝ) : HasDerivAt (pit u v) (2*base*(x-u)) x := by
  convert ((((hasDerivAt_id' x).sub_const u).pow 2).const_mul base).const_add v using 1
  ring

theorem arc_bounds (hb : Low b) (hk : k ≤ 2*n) (hx : |x| ≤ 1) :
    1/3 < arc b k x ∧ (k%2 = 0 → 5/6 < arc b k x) ∧ (k%2 = 1 → arc b k x < 5/6) := by
  have hu : (x-loc n k)^2 ≤ 4 := by
    have ht := abs_lt.mp (loc_small hk)
    have h1 := abs_le.mp hx
    nlinarith [ht.1,ht.2,h1.1,h1.2]
  by_cases he : k%2 = 0
  · rw [arc_even he,cap,base]
    exact ⟨by linarith,fun _ => by linarith,fun h => False.elim (by omega)⟩
  have ho : k%2 = 1 := by omega
  have hl := hb ⟨k/2,by omega⟩
  rw [arc_odd ho (by omega),pit,base]
  exact ⟨by linarith [hl.1,sq_nonneg (x-loc n k)],fun h => False.elim (he h),
    fun _ => by linarith [hl.2]⟩

theorem between_or_loc (n r : ℕ) (hl : loc n 0 ≤ x) (hu : x ≤ loc n r) :
    (∃ k ≤ r, x = loc n k) ∨ (∃ k < r, x ∈ Ioo (loc n k) (loc n (k+1))) := by
  induction r with
  | zero => exact .inl ⟨0,le_rfl,le_antisymm hu hl⟩
  | succ r ih =>
    rcases hu.eq_or_lt with h|h
    · exact .inl ⟨r+1,le_rfl,h⟩
    rcases le_or_gt x (loc n r) with ht|ht
    · rcases ih ht with ⟨k,hk,hx⟩|⟨k,hk,hx⟩
      · exact .inl ⟨k,by omega,hx⟩
      exact .inr ⟨k,by omega,hx⟩
    exact .inr ⟨r,Nat.lt_succ_self _,ht,h⟩

theorem middle_large (hb : Low b) (hx : |x| ≤ 1) : 1/3 < middle b x := by
  rcases lt_or_ge x (loc n 0) with h|h
  · rw [(middle_left b h).eq_of_nhds,← arc_even (b := b) (k := 0) (n := n) (by decide)]
    exact (arc_bounds hb (Nat.zero_le _) hx).1
  rcases lt_or_ge (loc n (2*n)) x with hu|hu
  · rw [(middle_right b hu).eq_of_nhds,← arc_even (b := b) (k := 2*n) (n := n) (by omega)]
    exact (arc_bounds hb le_rfl hx).1
  rcases between_or_loc n _ h hu with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · rw [he,(middle_near b hk).eq_of_nhds]
    exact (arc_bounds hb hk (he ▸ hx)).1
  rw [middle_between b hk (Ioo_subset_Icc_self he),part]
  have hL := (arc_bounds hb hk.le hx).1
  have hR := (arc_bounds hb (show k+1 ≤ 2*n from hk) hx).1
  obtain ⟨ha,hb⟩ := sweep_range n k x
  rcases le_total (arc b k x) (arc b (k+1) x) with hh|hh
  · exact lt_add_of_lt_of_nonneg hL (mul_nonneg ha (sub_nonneg.mpr hh))
  nlinarith [mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr hh)]

theorem middle_d (b : Fin n → ℝ) (hk : k < 2*n) (hx : x ∈ Ioo (loc n k) (loc n (k+1))) :
    deriv (middle b) x =
      (1-sweep n k x)*deriv (arc b k) x + sweep n k x*deriv (arc b (k+1)) x +
      deriv (sweep n k) x*(arc b (k+1) x - arc b k x) := by
  have hm : middle b =ᶠ[𝓝 x] fun y => arc b k y + sweep n k y*(arc b (k+1) y-arc b k y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact middle_between b hk (Ioo_subset_Icc_self hy)
  have hl := ((arc_sm b k).differentiable (by simp) x).hasDerivAt
  have hr := ((arc_sm b (k+1)).differentiable (by simp) x).hasDerivAt
  have ht := ((sweep_sm n k).differentiable (by simp) x).hasDerivAt
  rw [hm.deriv_eq]
  erw [(hl.add (ht.mul (hr.sub hl))).deriv,Pi.sub_apply]
  ring

theorem middle_deriv_ne (hb : Low b) (hk : k < 2*n) (hx : x ∈ Ioo (loc n k) (loc n (k+1))) :
    deriv (middle b) x ≠ 0 := by
  have hu : |x| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [(abs_lt.mp (loc_small hk.le)).1,hx.1],
      by linarith [(abs_lt.mp (loc_small (show k+1 ≤ 2*n from hk))).2,hx.2]⟩
  have hl := (arc_bounds hb hk.le hu).2
  have hr := (arc_bounds hb (show k+1 ≤ 2*n from hk) hu).2
  have h0 := (sweep_mono n k).deriv_nonneg (x := x)
  have h1 := sweep_range n k x
  rw [middle_d b hk hx]
  by_cases he : k%2 = 0
  · have ho : (k+1)%2 = 1 := by omega
    have hi := mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr ((hr.2 ho).le.trans (hl.1 he).le))
    have hd : deriv (arc b k) x < 0 := by
      rw [arc_even he,(cap_d _ _).deriv,base]
      linarith [hx.1]
    have hd' : deriv (arc b (k+1)) x < 0 := by
      rw [arc_odd ho (by omega),(pit_d _ _ _).deriv,base]
      linarith [hx.2]
    exact ne_of_lt (by linarith only [hi,Sector.mix_pos (neg_pos.mpr hd) (neg_pos.mpr hd') h1])
  have ho : k%2 = 1 := by omega
  have he' : (k+1)%2 = 0 := by omega
  have hi := mul_nonneg h0 (sub_nonneg.mpr ((hl.2 ho).le.trans (hr.1 he').le))
  have hd : 0 < deriv (arc b k) x := by
    rw [arc_odd ho hk,(pit_d _ _ _).deriv,base]
    linarith [hx.1]
  have hd' : 0 < deriv (arc b (k+1)) x := by
    rw [arc_even he',(cap_d _ _).deriv,base]
    linarith [hx.2]
  exact ne_of_gt (add_pos_of_pos_of_nonneg (Sector.mix_pos hd hd' h1) hi)

theorem middle_peak (b : Fin n → ℝ) (i : Fin (n+1)) :
    middle b =ᶠ[𝓝 (peak i)] cap (peak i) := by
  rw [← arc_peak b i]
  exact middle_near b (index_le (.inl i))

theorem middle_gap (b : Fin n → ℝ) (j : Fin n) :
    middle b =ᶠ[𝓝 (gap j)] pit (gap j) (b j) := by
  rw [← arc_gap b j]
  exact middle_near b (index_le (.inr j))

end MountainPasses.Ridge
