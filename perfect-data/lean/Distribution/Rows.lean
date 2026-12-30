import Distribution.Pulse

open Set Filter Topology Metric
noncomputable section
namespace Distribution

/-- Relative to the closed unit interval. Finite unions make the
closed sets in each row increasing without altering the represented set. -/
def Fsd (S : Set ℝ) : Prop :=
  ∃ F : ℕ → ℕ → Set ℝ, (∀ n j, IsClosed (F n j)) ∧ (∀ n, Monotone (F n)) ∧
    ∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ ∀ n, ∃ j, t ∈ F n j

/-- A bounded continuous function with exactly the specified closed zero
set. The distance to the empty set is treated separately. -/
private theorem det_dist {F : Set ℝ} (hc : IsClosed F) :
    ∃ d : ℝ → ℝ, Continuous d ∧ (∀ t, d t ≤ 1) ∧ (∀ t ∈ F, d t = 0) ∧
       ∀ t ∉ F, 0 < d t := by
  by_cases h : F.Nonempty
  · refine ⟨fun t => min 1 (infDist t F), continuous_const.min
      (continuous_infDist_pt F),fun _ => min_le_left _ _,?_,?_⟩
    · intro t ht
      simp only [infDist_zero_of_mem ht,min_eq_right zero_le_one]
    · intro t ht
      exact lt_min one_pos ((hc.notMem_iff_infDist_pos h).mp ht)
  have e := not_nonempty_iff_eq_empty.mp h
  exact ⟨fun _ => 1,continuous_const,fun _ => le_rfl, by simp [e], fun _ _ => one_pos⟩

def row (m : ℕ) := (Nat.unpair m).1

/-- For a parameter in the set, each fixed row has only finitely many
active entries. Otherwise one row has arbitrarily late definite hits. -/
theorem row_tests {S : Set ℝ} (h : Fsd S) :
    ∃ w : ℕ → ℝ → ℝ, (∀ m, Continuous (w m)) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        (t ∈ S → ∀ n, {m | row m = n ∧ w m t ∈ Ioo (0:ℝ) 4}.Finite) ∧
        (t ∉ S → ∃ n, ∀ M : ℕ, ∃ m ≥ M, row m = n ∧ w m t ∈ Icc (1:ℝ) 2) := by
  obtain ⟨F,hF,hmono,hS⟩ := h
  choose d hd hu hz hp using fun n j => det_dist (hF n j)
  let j (m : ℕ) := (Nat.unpair (Nat.unpair m).2).1
  let k (m : ℕ) := (Nat.unpair (Nat.unpair m).2).2
  let w (m : ℕ) (t : ℝ) := ((k m:ℝ)+1) * d (row m) (j m) t
  refine ⟨w, fun _ => continuous_const.mul (hd _ _), ?_⟩
  intro t ht
  constructor
  · intro hmem n
    obtain ⟨J,hJ⟩ := (hS t ht).mp hmem n
    have fin (i : ℕ) : {m | row m = n ∧ j m = i ∧ w m t ∈ Ioo (0:ℝ) 4}.Finite := by
      obtain ⟨K,hK⟩ := exists_nat_gt (4 / d n i t)
      refine (finite_Iic (Nat.pair n (Nat.pair i K))).subset ?_
      intro m hm
      obtain ⟨ha,hb,hc⟩ := hm
      unfold w at hc
      rw [ha,hb] at hc
      have hpos : 0 < d n i t := pos_of_mul_pos_right hc.1 (by positivity)
      have hk : k m < K := by
        have hlt := (lt_div_iff₀ hpos).mpr hc.2
        have : (k m : ℝ) < (K:ℝ) := by linarith
        exact_mod_cast this
      have ee : Nat.pair n (Nat.pair i (k m)) = m := by
        rw [← ha,← hb]
        exact (congrArg (Nat.pair (row m)) (Nat.pair_unpair (Nat.unpair m).2)).trans
          (Nat.pair_unpair m)
      exact (ee ▸ (Nat.pair_lt_pair_right n (Nat.pair_lt_pair_right i hk))).le
    refine ((finite_Iio J).biUnion (fun i _ => fin i)).subset ?_
    intro m hm
    obtain ⟨ha,hb⟩ := hm
    have hj : j m < J := by
      by_contra! hge
      have hv := hz n (j m) t (hmono n hge hJ)
      have hx := hb.1
      simp only [w,ha,hv,mul_zero,lt_self_iff_false] at hx
    exact mem_iUnion₂.mpr ⟨j m,hj,ha,rfl,hb⟩
  intro hne
  have hu' : ¬ ∀ n, ∃ j, t ∈ F n j := mt (hS t ht).mpr hne
  push_neg at hu'
  obtain ⟨n,hn⟩ := hu'
  refine ⟨n,fun M => ?_⟩
  let x := d n M t
  let l := ⌊1 / x⌋₊
  have hx : 0 < x := hp n M t (hn M)
  have hx1 : x ≤ 1 := hu n M t
  have hlo : 1 < ((l:ℝ)+1) * x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  have hhi : (l:ℝ) * x ≤ 1 := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  refine ⟨Nat.pair n (Nat.pair M l), (Nat.left_le_pair M l).trans
    (Nat.right_le_pair _ _), by simp [row],?_⟩
  simp only [w,k,j,row,Nat.unpair_pair]
  change ((l:ℝ)+1) * x ∈ Icc (1:ℝ) 2
  exact ⟨hlo.le,by linarith⟩

end Distribution
