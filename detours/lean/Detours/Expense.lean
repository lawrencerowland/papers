import Detours.Distance

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

/- Count all drops in order. The account can jump and need not be tight.
   On the published time interval its existence is equivalent to Within. -/
def Account (g : ℝ → ℝ) (a b B : ℝ) :=
  ∃ w : ℝ → ℝ, w b - w a ≤ B ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ b →
    w s ≤ w t ∧ g s - g t ≤ w t - w s

variable {g : ℝ → ℝ} {a b c d e B C s t : ℝ}

def receipts (g : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (τ : ℕ → ℝ), Monotone τ ∧ τ 0 = -1 ∧ τ n = t ∧
     ∑ i ∈ Finset.range n, max (g (τ i) - g (τ (i+1))) 0 = r}

theorem append_drop {r : ℝ} (hr : r ∈ receipts g s) (hst : s ≤ t) :
    r + max (g s - g t) 0 ∈ receipts g t := by
  obtain ⟨n,τ,hm,ha,hb,rfl⟩ := hr
  let σ := fun i => if i ≤ n then τ i else t
  have hs (i) (hi : i ≤ n) : σ i = τ i := if_pos hi
  have he : σ (n+1) = t := if_neg (by omega)
  refine ⟨n+1,σ,?_,(hs 0 (Nat.zero_le n)).trans ha,he,?_⟩
  · intro i j hij
    by_cases hj : j ≤ n
    · rw [hs i (hij.trans hj), hs j hj];exact hm hij
    change σ i ≤ σ j
    rw [show σ j = t from if_neg hj]
    by_cases hi : i ≤ n
    · rw [hs i hi];exact (hm hi).trans (hb ▸ hst)
    exact le_of_eq (if_neg hi)
  rw [Finset.sum_range_succ,he,hs n le_rfl,hb]
  apply congrArg (· + max (g s - g t) 0)
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [hs i h.le,hs (i+1) h]

theorem account_iff : Account g (-1) 1 B ↔ Within g B := by
  constructor
  · rintro ⟨w,hb,hw⟩ n τ hm ha he
    refine le_trans (b := ∑ i ∈ Finset.range n, (w (τ (i+1))-w (τ i))) ?_ ?_
    · apply Finset.sum_le_sum
      intro i hi
      obtain ⟨h,h'⟩ := hw _ _ (ha ▸ hm (Nat.zero_le i)) (hm (Nat.le_succ i))
        (he ▸ hm (Finset.mem_range.mp hi))
      exact max_le h' (sub_nonneg.mpr h)
    rw [Finset.sum_range_sub (fun i => w (τ i)),ha,he]
    exact hb
  intro h
  have h0 : 0 ∈ receipts g (-1) := ⟨0,fun _ => -1,monotone_const,rfl,rfl,by simp⟩
  have hu : ∀ r ∈ receipts g 1, r ≤ B := by
    rintro _ ⟨n,τ,hm,ha,he,rfl⟩
    exact h n τ hm ha he
  have hbd (x) (hx : x ≤ (1:ℝ)) : BddAbove (receipts g x) :=
    ⟨B,fun _ hr => (le_add_of_nonneg_right (le_max_right _ _)).trans
      (hu _ (append_drop hr hx))⟩
  let w := fun x => sSup (receipts g x)
  refine ⟨w,?_,?_⟩
  · have hs : 0 ≤ w (-1) := le_csSup (hbd _ (by norm_num)) h0
    have ht : w 1 ≤ B := csSup_le ⟨_,append_drop h0 (by norm_num : (-1:ℝ) ≤ 1)⟩ hu
    linarith
  intro x y hx hxy hy
  have he : w x ≤ w y - max (g x - g y) 0 := by
    apply csSup_le ⟨_,append_drop h0 hx⟩
    exact fun _ hr => le_sub_iff_add_le.mpr (le_csSup (hbd y hy) (append_drop hr hxy))
  constructor <;> linarith [le_max_left (g x-g y) 0,le_max_right (g x-g y) 0]

theorem Account.bigger (h : Account g a b B) (hc : B ≤ C) : Account g a b C := by
  obtain ⟨w,hb,hw⟩ := h
  exact ⟨w,hb.trans hc,hw⟩

theorem Account.pull {u : ℝ → ℝ} (h : Account g a b B) (he : c ≤ d)
    (hi : MapsTo u (Icc c d) (Icc a b)) (hm : MonotoneOn u (Icc c d)) :
    Account (g ∘ u) c d B := by
  obtain ⟨w,hb,hw⟩ := h
  have hx := hi (left_mem_Icc.mpr he)
  have hy := hi (right_mem_Icc.mpr he)
  refine ⟨w ∘ u,?_,fun s t hs hst ht =>
    hw _ _ (hi ⟨hs,hst.trans ht⟩).1 (hm ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst)
      (hi ⟨hs.trans hst,ht⟩).2⟩
  simp only [Function.comp_apply]
  linarith [(hw _ _ le_rfl hx.1 hx.2).1,(hw _ _ hy.1 hy.2 le_rfl).1]

abbrev yard := dry (fun _ => (0:ℝ)) 0

def Can (f : Plane → ℝ) (p q : Plane) (d B : ℝ) :=
  ∃ T : Trip yard p q d, Account (f ∘ T.go) 0 d B

def Shortest (f : Plane → ℝ) (d B : ℝ) :=
  ∀ e : ℝ, Can f P Q e B → d ≤ e

variable {f : Plane → ℝ} {p q : Plane}

theorem Can.bigger (h : Can f p q d B) (hc : B ≤ C) : Can f p q d C := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T,hT.bigger hc⟩

theorem Can.swap (h : Can f P Q d B) : Can (other f) P Q d B := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T.swap,hT⟩

theorem Shortest.swap (h : Shortest f d B) : Shortest (other f) d B :=
  fun _ hc => h _ hc.swap

end Descent
end Detours
