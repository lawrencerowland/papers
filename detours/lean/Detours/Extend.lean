import Detours.Local

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

variable {N M J : Plan} {k i b : ℕ} {R : ℝ → ℝ}

def Faster (N : Plan) (R : ℝ → ℝ) :=
  ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < L (mountain N) δ

/-- Leave the first k strips alone. New frequencies satisfy bounds through
order i on every strip that changes. -/
structure Extend (k i : ℕ) (N M : Plan) : Prop where
  same : Agree k N M
  more : ∀ n, N n ≤ M n
  guard : ∀ n, N n ≠ M n → ∀ j ≤ i, |frequency M n|^j ≤ exp ((n:ℝ)/2)

theorem Extend.refl (k i : ℕ) (N : Plan) : Extend k i N N :=
  ⟨Agree.refl _ _,fun _ => le_rfl,fun _ h => (h rfl).elim⟩

theorem Extend.trans (h : Extend k i N M) (h' : Extend k i M J) : Extend k i N J := by
  refine ⟨h.same.trans h'.same,fun n => (h.more n).trans (h'.more n),?_⟩
  intro n hn j hj
  by_cases he : M n = J n
  · have hv := h.guard n (fun hm => hn (hm.trans he)) j hj
    simpa only [frequency,he] using hv
  exact h'.guard n he j hj

theorem Extend.mono {l : ℕ} (h : Extend k i N M) (hk : b ≤ k) (hi : l ≤ i) :
    Extend b l N M :=
  ⟨h.same.mono hk,h.more,fun n he j hj => h.guard n he j (hj.trans hi)⟩

theorem extend (hn : Good N) (hm : Good M) (k i : ℕ) :
    ∃ J, Good J ∧ Extend k i N J ∧ ∀ᶠ n in atTop, M n ≤ J n := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Iic i, |frequency M n|^j ≤ exp ((n:ℝ)/2) :=
    (finite_Iic i).eventually_all.mpr fun j _ => hm.slow j
  obtain ⟨m,hb⟩ := eventually_atTop.mp he
  let J : Plan := fun n => if n < max m k then N n else max (N n) (M n)
  have hc (n : ℕ) : N n ≤ J n := by unfold J;split;exact le_rfl;exact le_max_left _ _
  have hd (n : ℕ) (h : N n ≠ J n) : J n = M n ∧ max m k ≤ n := by
    have h1 : max m k ≤ n := by by_contra! hs;exact h (by simp only [J,if_pos hs])
    rw [show J n = max (N n) (M n) by simp only [J,if_neg h1.not_gt]] at h ⊢
    exact ⟨max_eq_right (le_of_not_ge fun h' => h (max_eq_left h').symm),h1⟩
  refine ⟨J,⟨fun n => (hn.many n).trans (hc n),?_⟩,⟨?_,hc,?_⟩,?_⟩
  · intro j
    filter_upwards [hn.slow j,hm.slow j] with n h h'
    by_cases hp : N n = J n
    · simpa only [frequency,hp] using h
    simpa only [frequency,(hd n hp).1] using h'
  · intro n h
    simp only [J,if_pos (h.trans_le (le_max_right m k))]
  · intro n h j hj
    obtain ⟨hv,ht⟩ := hd n h
    unfold frequency
    rw [hv]
    exact hb n ((le_max_left _ _).trans ht) j hj
  filter_upwards [eventually_ge_atTop (max m k)] with n hn'
  simp only [J,if_neg hn'.not_gt]
  exact le_max_right _ _

theorem scheduled (hR : Subpower R) : Good (schedule R) :=
  ⟨enough R, slow_schedule hR⟩

theorem faster (hg : Good N) (hR : Subpower R)
    (hN : ∀ᶠ n in atTop, schedule R n ≤ N n) : Faster N R := by
  intro C
  filter_upwards [rising.eventually (sized hR zero_lt_one),
    rising.eventually (eventually_ge_atTop 32),
    (tendsto_natCast_atTop_atTop.comp rising).eventually (eventually_ge_atTop (8*C)),
    rising.eventually hN,Ioo_mem_nhdsGT zero_lt_one] with δ hs hn hc ht hd
  have hw := covered hd.1 hd.2
  have h1 : 8*C ≤ (index δ:ℝ) := hc
  have h2 := hs.2.2 _ hw
  apply lt_of_lt_of_le _ (cost_floor hg.slow hn (hg.many _) hd.1 hw.2)
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num))
  rw [lt_div_iff₀ (by norm_num),schedule,Nat.cast_add,Nat.cast_one]
  apply lt_of_le_of_lt _ (Nat.lt_floor_add_one _)
  rw [show C * (1+|R δ|) * 8 = 8*C*(1+|R δ|) by ring]
  exact mul_le_mul h1 (add_le_add le_rfl h2) (by positivity) (Nat.cast_nonneg _)


theorem faster_extension (hn : Good N) (hR : Subpower R) (k i : ℕ) :
    ∃ J, Good J ∧ Extend k i N J ∧ Faster J R := by
  obtain ⟨J,hj,he,hu⟩ := extend hn (scheduled hR) k i
  exact ⟨J,hj,he,faster hj hR hu⟩

end Waves
end Detours
