import Paired.Geometry

/-! An attained pass and an exact budget for total positive descent. -/
noncomputable section
open Set TwoSummits
namespace Paired

variable {s t : ℝ}

theorem trail : Walk spine id := by
  refine ⟨spine_smooth.continuous.continuousOn,continuousOn_id,left_spine,rfl,right_spine,rfl,?_⟩
  intro t ht
  have hm : t ∈ strip := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨spine_mem hm,hm⟩

theorem forced (deep : Bool) {X Y : ℝ → ℝ} (hw : Walk X Y) :
    ∃ t ∈ times, height deep (X t) (Y t) ≤ saddle deep := by
  obtain ⟨t,ht,hy⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1]; norm_num)
  have hh := below_row deep (hw.2.2.2.2.2.2 t ht).1 (hw.2.2.2.2.2.2 t ht).2
  rw [hy,pass_level] at hh
  exact ⟨t,ht,by rw [hy]; exact hh⟩

theorem over_pass (deep : Bool) (ht : t ∈ times) : saddle deep ≤ row deep t := by
  rw [← pass_level]
  rcases le_total t 0 with h|h
  · exact (descent deep).antitoneOn ⟨ht.1,h⟩ (by norm_num) h
  · exact (ascent deep).monotoneOn (by norm_num) ⟨h,ht.2⟩ h

theorem best_floor (deep : Bool) (L : ℝ) :
    (∃ X Y, Walk X Y ∧ ∀ t ∈ times, L ≤ height deep (X t) (Y t)) ↔ L ≤ saddle deep := by
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hm⟩ := forced deep hw
    exact (h t ht).trans hm
  intro h
  refine ⟨spine,id,trail,?_⟩
  intro t ht
  rw [id,on_spine deep (show t ∈ strip from (trail.2.2.2.2.2.2 t ht).2)]
  exact h.trans (over_pass deep ht)

theorem one_step (deep : Bool) (hs : s ∈ times) (ht : t ∈ times) (hst : s ≤ t) :
    max (row deep s - row deep t) 0 ≤ row deep (min s 0) - row deep (min t 0) := by
  rcases le_total t 0 with h|h
  · rw [min_eq_left h,min_eq_left (hst.trans h)]
    exact max_le le_rfl (sub_nonneg.mpr
      ((descent deep).antitoneOn ⟨hs.1,hst.trans h⟩ ⟨ht.1,h⟩ hst))
  rw [min_eq_right h]
  rcases le_total s 0 with h'|h'
  · rw [min_eq_left h',pass_level]
    exact max_le (sub_le_sub_left (over_pass deep ht) _) (sub_nonneg.mpr (over_pass deep hs))
  rw [min_eq_right h',sub_self]
  exact max_le (sub_nonpos.mpr ((ascent deep).monotoneOn ⟨h',hs.2⟩ ⟨h,ht.2⟩ hst)) le_rfl

/-- The sum of all downward increments is bounded on every ordered partition. -/
theorem trail_budget (deep : Bool) :
    Within (fun t => height deep (spine t) t) (800-saddle deep) := by
  intro n τ hm ha hb
  let f := fun i => row deep (min (τ i) 0)
  have hr (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  have he (i : ℕ) (hi : i ≤ n) : height deep (spine (τ i)) (τ i) = row deep (τ i) :=
    on_spine deep (trail.2.2.2.2.2.2 _ (hr i hi)).2
  refine le_trans (b := ∑ i ∈ Finset.range n, (f i - f (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have ht := Finset.mem_range.mp hi
    dsimp only
    rw [he i ht.le,he (i+1) ht]
    exact one_step deep (hr i ht.le) (hr (i+1) ht) (hm (Nat.le_succ i))
  rw [Finset.sum_range_sub']
  simp [f,ha,hb]

theorem least_descent (deep : Bool) (L : ℝ) :
    (∃ X Y, Walk X Y ∧ Within (fun t => height deep (X t) (Y t)) L) ↔
      800 - saddle deep ≤ L := by
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hm⟩ := forced deep hw
    have h' := includes_drop h ht
    rw [hw.2.2.1,hw.2.2.2.1,left_peak] at h'
    linarith
  intro h
  exact ⟨spine,id,trail,fun n τ hm ha hb => (trail_budget deep n τ hm ha hb).trans h⟩

theorem exact_budgets (L : ℝ) :
    ((∃ X Y, Walk X Y ∧ Within (fun t => height false (X t) (Y t)) L) ↔ 90 ≤ L) ∧
    ((∃ X Y, Walk X Y ∧ Within (fun t => height true (X t) (Y t)) L) ↔ 440 ≤ L) := by
  rw [least_descent,least_descent]
  norm_num [saddle]

end Paired
