import Climb.Road
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours Detours.Descent
namespace Climb


variable {d b B a s t u : ℝ} {f g : Plane → ℝ}

def billed (f : Plane → ℝ) {d : ℝ} (T : Trip frame P Q d) (b : ℝ) :=
  Within (fun t => f (T.go (d * Down.clock t))) b

def climbs (f : Plane → ℝ) {d : ℝ} (T : Trip frame P Q d) (b : ℝ) :=
  ∀ (n : ℕ) (τ : ℕ → ℝ), Monotone τ → τ 0 = -1 → τ n = 1 →
    ∑ i ∈ Finset.range n,
      max (f (T.go (d * Down.clock (τ (i+1)))) - f (T.go (d * Down.clock (τ i)))) 0 ≤ b

def winning (f : Plane → ℝ) (l : ℝ) {d : ℝ} (T : Trip frame P Q d) (b : ℝ) :=
  billed f T b ∧ Price.best f l d b

def shortest (f : Plane → ℝ) (b d : ℝ) :=
  fits f d b ∧ ∀ e, fits f e b → d ≤ e

def shares (f g : Plane → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → ∀ d : ℝ, ∀ T : Trip frame P Q d, ∀ b : ℝ,
    (winning f l T b ↔ winning g l T b) ∧
    (winning f l T b → ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t))

theorem up_down {k : ℝ → ℝ} (he : k (-1) = k 1) (n : ℕ) (τ : ℕ → ℝ)
    (h₀ : τ 0 = -1) (h₁ : τ n = 1) :
    ∑ i ∈ Finset.range n, max (k (τ (i+1)) - k (τ i)) 0 =
      ∑ i ∈ Finset.range n, max (k (τ i) - k (τ (i+1))) 0 := by
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  have hh (a b : ℝ) : max (b-a) 0 - max (a-b) 0 = b-a := by
    rcases le_total a b with h|h
    · rw [max_eq_left (by linarith : 0 ≤ b-a),max_eq_right (by linarith : a-b ≤ 0),sub_zero]
    rw [max_eq_right (by linarith : b-a ≤ 0),max_eq_left (by linarith : 0 ≤ a-b)]
    ring
  simp_rw [hh]
  rw [Finset.sum_range_sub (fun i => k (τ i)),h₁,h₀,he,sub_self]

variable (T : Trip frame P Q d)

theorem same_bill (hf : Admissible f) : billed f T b ↔ climbs f T b := by
  let k := fun t => f (T.go (d * Down.clock t))
  have he : k (-1) = k 1 := by
    norm_num [k,Down.clock,T.start,T.stop,P,Q,hf.left,hf.right]
  constructor
  · intro h n τ hm h₀ h₁
    rw [up_down he n τ h₀ h₁]
    exact h n τ hm h₀ h₁
  intro h n τ hm h₀ h₁
  rw [← up_down he n τ h₀ h₁]
  exact h n τ hm h₀ h₁

include T in
theorem len4 : 4 ≤ d := by
  have h := T.cost
  norm_num [span,P,Q] at h
  exact h

theorem account : billed f T b ↔ Account (f ∘ T.go) 0 d b := by
  constructor
  · intro hT
    have h : 0 < d := by linarith [len4 T]
    let v := fun x => 2*x/d-1
    have hv : MapsTo v (Icc 0 d) times := by
      intro x hx
      have hx' := div_nonneg (show 0 ≤ 2*x by linarith [hx.1]) h.le
      have hy := (div_le_iff₀ h).mpr (by linarith [hx.2] : 2*x ≤ 2*d)
      unfold v;constructor <;> linarith
    have hm : MonotoneOn v (Icc 0 d) := fun _ _ _ _ hxy =>
      sub_le_sub (div_le_div_of_nonneg_right (by linarith) h.le) le_rfl
    have hz := (account_iff.mpr hT).pull T.nonneg hv hm
    have he : (fun t => f (T.go (d * Down.clock t))) ∘ v = f ∘ T.go := by
      ext x
      simp only [Function.comp_apply,Down.clock,v]
      rw [show d*((2*x/d-1+1)/2) = x by field_simp;ring]
    rw [he] at hz
    exact hz
  intro hT
  have hm : Monotone (fun x => d * Down.clock x) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (Down.clock_mono h) T.nonneg
  have hu : MapsTo (fun x => d * Down.clock x) times (Icc 0 d) := by
    intro t ht
    exact ⟨mul_nonneg T.nonneg (Down.clock_in ht).1,
      (mul_le_mul_of_nonneg_left (Down.clock_in ht).2 T.nonneg).trans_eq (mul_one d)⟩
  exact account_iff.mp (hT.pull (by norm_num) hu (hm.monotoneOn _))

theorem bill_of_same (hf : billed f T b)
    (he : ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t)) : billed g T b := by
  obtain ⟨w,hw,hh⟩ := (account T).mp hf
  apply (account T).mpr
  refine ⟨w,hw,?_⟩
  intro s t hs hst ht
  simpa only [Function.comp_apply,he s ⟨hs,hst.trans ht⟩,he t ⟨hs.trans hst,ht⟩] using hh s t hs hst ht

theorem two_drops (hf : billed f T b) (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u)
    (hu : u ≤ d) : f P - f (T.go s) + (f (T.go t) - f (T.go u)) ≤ b := by
  obtain ⟨w,hw,hh⟩ := (account T).mp hf
  have h₁ := (hh 0 s le_rfl hs (hst.trans (htu.trans hu))).2
  have h₂ := (hh t u (hs.trans hst) htu hu).2
  simp only [Function.comp_apply,T.start] at h₁ h₂
  linarith [(hh s t hs hst (htu.trans hu)).1,(hh u d (hs.trans (hst.trans htu)) hu le_rfl).1]

theorem visits (hd : s ≤ d) (ha : (T.go s).2 ≤ a) (hb : a ≤ 1) :
    ∃ t ∈ Icc s d, (T.go t).2 = a := by
  have hu : a ∈ Icc (T.go s).2 (T.go d).2 := ⟨ha,by rw [T.stop];exact hb⟩
  exact intermediate_value_Icc hd T.lipschitz.continuous.snd.continuousOn hu

theorem through (ht : t ∈ Icc (0:ℝ) d) :
    |-1 - (T.go t).1| + |-1 - (T.go t).2| + (|(T.go t).1 - 1| + |(T.go t).2 - 1|) ≤ d := by
  have h := add_le_add (T.speed 0 t ht.1) (T.speed t d ht.2)
  simp only [T.start,T.stop,span,P,Q] at h
  linarith

theorem east_bound (ht : t ∈ Icc (0:ℝ) d) : 2 + 2 * |(T.go t).1| ≤ d := by
  have h := through T ht
  generalize (T.go t).1 = x, (T.go t).2 = y at *
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith [neg_le_abs (-1-x),le_abs_self (x-1),neg_le_abs (-1-y),neg_le_abs (y-1)]
  rw [abs_of_nonpos hx]
  linarith [le_abs_self (-1-x),neg_le_abs (x-1),neg_le_abs (-1-y),neg_le_abs (y-1)]

theorem north_bound (ht : t ∈ Icc (0:ℝ) d) : 2 + 2 * |(T.go t).2| ≤ d := by
  have h := through T ht
  generalize (T.go t).1 = x, (T.go t).2 = y at *
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy]
    linarith [neg_le_abs (-1-x),neg_le_abs (x-1),neg_le_abs (-1-y),le_abs_self (y-1)]
  rw [abs_of_nonpos hy]
  linarith [neg_le_abs (-1-x),neg_le_abs (x-1),le_abs_self (-1-y),neg_le_abs (y-1)]

end Climb
