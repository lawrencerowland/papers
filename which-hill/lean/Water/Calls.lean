import Water.Gate

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}


/-! Ordered first visits give a nondecreasing record of all map
length already used, even on routes with arbitrary backtracking. -/

theorem first {X Y : ℝ → ℝ} (h : Walk X Y) :
    ∃ T : ℝ → ℝ, MapsTo T times times ∧ MonotoneOn T times ∧
      ∀ y ∈ times, Y (T y) = y := by
  have hi (y : ℝ) (hy : y ∈ times) : ∃ s, IsLeast {t ∈ times | Y t = y} s := by
    have hs : IsClosed {t ∈ times | Y t = y} :=
      isClosed_Icc.isClosed_eq h.2.1 continuousOn_const
    apply (isCompact_Icc.of_isClosed_subset hs (fun _ hv => hv.1)).exists_isLeast
    exact intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) h.2.1
      (by rw [h.2.2.2.1,h.2.2.2.2.2.1];exact hy)
  choose! T hT using hi
  refine ⟨T,fun _ h => (hT _ h).1.1,?_,fun _ h => (hT _ h).1.2⟩
  intro x hx y hy he
  have ht := (hT y hy).1.1
  obtain ⟨t,ht',ho⟩ := intermediate_value_Icc ht.1
    (h.2.1.mono (Icc_subset_Icc le_rfl ht.2))
    (show x ∈ Icc (Y (-1)) (Y (T y)) by rw [h.2.2.2.1,(hT _ hy).1.2];exact ⟨hx.1,he⟩)
  exact ((hT x hx).2 ⟨⟨ht'.1,ht'.2.trans ht.2⟩,ho⟩).trans ht'.2

theorem earlier {f : Plane → ℝ} {s : ℝ} (h : finiteAt f s) :
    ∃ X V : ℝ → ℝ, (∀ y ∈ times, s ≤ f (X y,y)) ∧
      ∀ y ∈ times, ∀ z ∈ times, y ≤ z → |X z-X y| ≤ V z-V y := by
  obtain ⟨X,Y,hw,he,hv⟩ := h
  obtain ⟨T,ht,hm,hy⟩ := first hw
  let p := fun t => (X t,Y t)
  let L := variationOnFromTo p times (-1)
  refine ⟨X ∘ T,L ∘ T,fun y h => ?_,fun y h z k e => ?_⟩
  · simpa only [Function.comp_apply,hy _ h] using he _ (ht h)
  have hh := ht h
  have hk := ht k
  have he := hm h k e
  have h' := variationOnFromTo.add hv.locallyBoundedVariationOn
    (show (-1:ℝ) ∈ times by norm_num [times]) hh hk
  have hu : BoundedVariationOn p (times ∩ Icc (T y) (T z)) :=
    hv.mono inter_subset_left
  simp only [Function.comp_apply,L,p,← h',add_sub_cancel_left,variationOnFromTo.eq_of_le _ _ he]
  rw [← Real.dist_eq]
  exact (show dist (X (T z)) (X (T y)) ≤ dist (p (T z)) (p (T y)) from
    le_max_left _ _).trans (hu.dist_le ⟨hk,he,le_rfl⟩ ⟨hh,le_rfl,he⟩)

theorem no_harmonic {V : ℕ → ℝ} (N : ℕ) {m c : ℝ} (hc : 0 < c)
    (hl : ∀ n, m ≤ V n) (hd : ∀ n, c / (↑(n+N:ℕ):ℝ) ≤ V n - V (n+1)) :
    False := by
  have hs : Summable (fun n : ℕ => c/(↑(n+N:ℕ):ℝ)) := by
    refine summable_of_sum_range_le (c := V 0-m) (fun _ => by positivity) ?_
    intro n
    refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hd i)).trans ?_
    rw [Finset.sum_range_sub']
    exact sub_le_sub_left (hl n) _
  have hh := hs.mul_left c⁻¹
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)) N).mp
  simpa only [← mul_div_assoc,inv_mul_cancel₀ hc.ne'] using hh


/-! Every row of phase t + 2πn samples a prescribed point of the swing. The row numbers decrease towards 0. -/

def station (u t : ℝ) (n : ℕ) := u / (t+n*(2*π))

theorem late (hu : 0 < u) (hy : 0 < y) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ t > (0:ℝ), station u t n ∈ Ioc (0:ℝ) y := by
  obtain ⟨N,hN⟩ := exists_nat_gt (u/y/(2*π))
  have hN' : 0 < (N:ℝ) := lt_trans (by positivity) hN
  refine ⟨N,by exact_mod_cast hN',fun n hn t ht => ?_⟩
  have hi := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp
    (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  unfold station
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [(div_lt_iff₀ hy).mp hi,mul_pos hy ht]

theorem pulse {n : ℕ} (hu : 0 < u) (ht : 0 < x)
    (he : station u x n ≤ 1/128) :
    centre u (station u x n) = gain u * sin x / 8 := by
  rw [centre_near _ he,wave,show u * (station u x n)⁻¹ = x+n*(2*π) by
    unfold station;field_simp,sin_add_nat_mul_two_pi]

theorem descent {i j : ℕ} (hu : 0 < u) (hx : 0 < x)
    (h : x+i*(2*π) ≤ y+j*(2*π)) : station u y j ≤ station u x i :=
  div_le_div_of_nonneg_left hu.le (by positivity) h

end Water.Thread
