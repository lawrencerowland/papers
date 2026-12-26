import Detours.Rolle

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour

variable {g : ℝ → ℝ} {a l r b : ℝ} {k n : ℕ}

/-- One contact in each half-open gap suffices. This includes both an
    intervening low point by continuity and a stationary point of a chord. -/
structure Marked (g : ℝ → ℝ) (a : ℝ) (A : Finset ℝ) : Prop where
  on : ∀ y ∈ A, y ∈ strip
  gap : ∀ y ∈ A, ∀ z ∈ A, y < z → ∃ w, (y ≤ w ∧ w < z) ∧ g w = a

structure Row (g : ℝ → ℝ) (a : ℝ) (u : ℕ → ℝ) (n : ℕ) : Prop where
  on : ∀ i, i < n → u i ∈ strip
  ord : ∀ i j, i < j → j < n → u i < u j
  mark : ∀ i, i+1 < n → ∃ z, (u i ≤ z ∧ z < u (i+1)) ∧ g z = a

theorem Row.contacts {u : ℕ → ℝ} (h : Row g a u n) (hk : k < n) :
    Contacts g a (u 0) (u k) k := by
  have hw (i : ℕ) (hi : i < k) : ∃ z, (u i ≤ z ∧ z < u (i+1)) ∧ g z = a :=
    h.mark i (by omega)
  choose! v hv he using hw
  have le (i j : ℕ) (hij : i ≤ j) (hj : j < n) : u i ≤ u j := by
    rcases hij.eq_or_lt with e|e
    · rw [e]
    exact (h.ord i j e hj).le
  refine ⟨v,fun i hi => ⟨⟨(le _ _ (Nat.zero_le i) (by omega)).trans (hv i hi).1,
    (hv i hi).2.le.trans (le _ _ hi hk)⟩,he i hi⟩,?_⟩
  intro i j hij hj
  exact (hv i (by omega)).2.trans_le ((le _ _ hij (by omega)).trans (hv j hj).1)

theorem Row.tail {u : ℕ → ℝ} (h : Row g a u n) (k : ℕ) :
    Row g a (fun i => u (k+i)) (n-k) := by
  refine ⟨fun i hi => h.on _ (by omega),
    fun i j hij hj => h.ord _ _ (by omega) (by omega),?_⟩
  intro i hi
  simpa only [Nat.add_assoc] using h.mark (k+i) (by omega)

def Funds (g : ℝ → ℝ) (k : ℕ) (a : ℝ) (p : ℝ → ℝ≥0∞) :=
  ∀ x ∈ strip, ∀ y ∈ strip, x < y → Contacts g a x y k →
    1 ≤ ∫⁻ z in Ioo x y, p z

theorem count {p : ℝ → ℝ≥0∞} (hk : 0 < k)
    (hp : Funds g k a p) {u : ℕ → ℝ} (h : Row g a u n) (b : ℝ)
    (hb : ∀ i, i < n → b ≤ u i) :
    (n : ℝ≥0∞) ≤ k * (1 + ∫⁻ z in strip ∩ Ici b, p z) := by
  induction n using Nat.strong_induction_on generalizing u b with
  | h n ih =>
    by_cases hl : n ≤ k
    · exact (Nat.cast_le.mpr hl).trans (le_mul_of_one_le_right (by simp) (by simp))
    have hkn : k < n := lt_of_not_ge hl
    have h0 := h.on 0 (by omega)
    have h1 := h.on k hkn
    have hsub : ∀ i, i < n-k → u k ≤ u (k+i) := by
      intro i hi
      cases i with
      | zero => exact le_rfl
      | succ i => exact (h.ord _ _ (by omega) (by omega)).le
    have hr := ih (n-k) (by omega) (h.tail k) (u k) hsub
    have hl' := hp _ h0 _ h1 (h.ord _ _ hk hkn) (h.contacts hkn)
    have hd : Disjoint (strip ∩ Ici (u k)) (Ioo (u 0) (u k)) :=
      disjoint_left.mpr fun _ hz hw => hw.2.not_ge hz.2
    have hu : strip ∩ Ici (u k) ∪ Ioo (u 0) (u k) ⊆ strip ∩ Ici b := by
      rintro z (hz|hz)
      · exact ⟨hz.1,(hb _ hkn).trans hz.2⟩
      exact ⟨⟨h0.1.trans hz.1.le,hz.2.le.trans h1.2⟩,(hb 0 (by omega)).trans hz.1.le⟩
    have hsum := add_le_add hr (mul_le_mul_of_nonneg_left hl' (show (0:ℝ≥0∞) ≤ k from bot_le))
    rw [mul_one,← Nat.cast_add,Nat.sub_add_cancel hkn.le,← mul_add,add_assoc,
        ← lintegral_union measurableSet_Ioo hd] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (lintegral_mono_set hu)) bot_le)

theorem count_marked {p : ℝ → ℝ≥0∞} (hk : 0 < k)
    (hp : Funds g k a p) {A : Finset ℝ} (h : Marked g a A) :
    (A.card : ℝ≥0∞) ≤ k * (1 + ∫⁻ z in strip, p z) := by
  let u (i : ℕ) := if hi : i < A.card then A.orderEmbOfFin rfl ⟨i,hi⟩ else (0:ℝ)
  have hu (i : ℕ) (hi : i < A.card) : u i ∈ A := by
    simp only [u,dif_pos hi]
    exact A.orderEmbOfFin_mem _ _
  have hv (i j : ℕ) (hij : i < j) (hj : j < A.card) : u i < u j := by
    simp only [u,dif_pos hj,dif_pos (hij.trans hj)]
    exact (A.orderEmbOfFin rfl).strictMono (show (⟨i,hij.trans hj⟩:Fin A.card) < ⟨j,hj⟩ from hij)
  have hw : Row g a u A.card :=
    ⟨fun i hi => h.on _ (hu _ hi), hv, fun i hi =>
      h.gap _ (hu i (by omega)) _ (hu _ hi) (hv _ _ (by omega) hi)⟩
  exact (count hk hp hw (-2) (fun _ hi => (hw.on _ hi).1)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (lintegral_mono_set inter_subset_left)) bot_le)

theorem count_set {p : ℝ → ℝ≥0∞} (hg : Continuous g) (hk : 0 < k)
    (hp : Funds g k a p) {A : Finset ℝ} (h : Separated g a A) :
    (A.card : ℝ≥0∞) ≤ k * (1 + ∫⁻ z in strip, p z) := by
  apply count_marked hk hp
  refine ⟨fun y hy => (h.on y hy).1,?_⟩
  intro y hy z hz hlt
  obtain ⟨w,hw,hg'⟩ := h.gap y hy z hz hlt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hw.1.le hg.continuousOn
    (show a ∈ Icc (g w) (g y) from ⟨hg'.le,(h.on y hy).2⟩)
  exact ⟨u,⟨hu.1,hu.2.trans_lt hw.2⟩,he⟩

end Detours
