import Climb.Crossings
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

def turn (n : ℕ) := 0.4 * (1-(-1:ℝ)^(n+1))
def gauge (k : ℕ) (p : Plane) := 2 * (k:ℝ) * r3 (southRing p)

theorem gauge_cont (k : ℕ) : Continuous (gauge k) :=
  continuous_const.mul (r3_smooth.continuous.comp south_cont)
theorem zero_gauge (k : ℕ) : gauge k P = 0 := by
  simp [gauge,start_layer,l3 (by norm_num : (0:ℝ) ≤ 0.25)]
theorem max_gauge (k : ℕ) : gauge k Q = 2 * (k:ℝ) := by
  simp [gauge,end_layer,h3 (by norm_num : (0.35:ℝ) ≤ 1)]

theorem gate_point {p : Plane} {n : ℕ} (hn : n+1 < 2*k)
    (hg : gauge k p = (n:ℝ)+1) :
    southRing p ∈ Ioo (0.25:ℝ) 0.35 ∧ centre k (southRing p) = turn n := by
  have hh : (n:ℝ)+1 < 2*(k:ℝ) := by exact_mod_cast hn
  unfold gauge at hg
  constructor
  · constructor
    · by_contra! h
      rw [l3 h,mul_zero] at hg
      linarith [Nat.cast_nonneg (α := ℝ) n]
    by_contra! h
    rw [h3 h,mul_one] at hg
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := Real.cos_nat_mul_pi_sub 0 (n+1)
  simp only [sub_zero,Real.cos_zero,mul_one,Nat.cast_add,Nat.cast_one] at hm
  rw [centre,phase,show 2*π*(k:ℝ)*r3 (southRing p) = ((n:ℝ)+1)*π by
    linarith [congrArg (· * Real.pi) hg],hm]
  rfl

theorem alternating (n : ℕ) : |turn n - turn (n+1)| = 0.8 := by
  rw [turn,turn,pow_succ (-1:ℝ) (n+1)]
  rw [show 0.4*(1-(-1:ℝ)^(n+1))-0.4*(1-(-1:ℝ)^(n+1)*(-1)) =
    (-0.8)*(-1:ℝ)^(n+1) by ring,abs_mul,abs_pow]
  norm_num

theorem forced_open (he : Small η) (hb : billed (land k η true) T c) (hc : c < 412+44*η)
    (hs : s ∈ Icc (0:ℝ) d) (ht : southRing (T.go s) ∈ Icc (0.25:ℝ) 0.35) :
    |(T.go s).1-centre k (southRing (T.go s))| < 0.05 := by
  have hl : southRing (T.go s) ≤ 0.5 := by linarith [ht.2]
  have hy := south_inside (show southRing (T.go s) < 1 by linarith)
  have h₁ := south_drop hb hs hl
  have hx : (T.go s).1 ∈ strip := ((show T.go s ∈ strip ×ˢ strip by rw [square_eq];exact T.inside s)).1
  by_contra! hh
  have h₂ := away k (T.go s).1 (1+(T.go s).2) _ hh
  have h₃ : land k η true (T.go s) =
      high η (mark (-1) (T.go s).1) (southRing (T.go s)) - (12+50*η) := by
    change land k η true ((T.go s).1,(T.go s).2) = _
    rw [south _ _ _ _ hy.le,at_floor _ _ _ _ (show layer (T.go s).1 (1+(T.go s).2) ≤ 0.4 from
      (by linarith [ht.2] : southRing (T.go s) ≤ 0.4)) h₂]
    change high η _ (southRing (T.go s)) - depth η 0 (southRing (T.go s)) = _
    rw [depth_core _ _ ht]
    ring
  linarith [(high_range he (mark_range okN hx) (southRing (T.go s))).2,he.1]

theorem reach_turn (he : Small η) (hb : billed (land k η true) T c) (hc : c < 412+44*η)
    {v : ℝ} (hv : 0 ≤ v) (pace : ∀ a s, a ≤ s → |(T.go a).1 - (T.go s).1| ≤ v*(s-a))
    (m : ℕ) (hm : m+1 < 2*k) :
    ∃ s ∈ Icc (0:ℝ) d, gauge k (T.go s) = (m:ℝ)+1 ∧
      |(T.go s).1 - turn m| < 0.05 ∧ 0.7 * (m:ℝ) ≤ v*s := by
  have hit (n : ℕ) (hn : n+1 < 2*k) (a : ℝ) (ha : a ∈ Icc (0:ℝ) d)
      (hp : gauge k (T.go a) ≤ (n:ℝ)+1) :
      ∃ s ∈ Icc a d, gauge k (T.go s) = (n:ℝ)+1 ∧ |(T.go s).1 - turn n| < 0.05 := by
    have hh : (n:ℝ)+1 < 2*(k:ℝ) := by exact_mod_cast hn
    have hv : (n:ℝ)+1 ∈ Icc (gauge k (T.go a)) (gauge k (T.go d)) := by
      rw [T.stop,max_gauge]
      exact ⟨hp,by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    obtain ⟨s,hs,hg⟩ := intermediate_value_Icc ha.2
      ((gauge_cont k).comp T.lipschitz.continuous).continuousOn hv
    obtain ⟨ht,heq⟩ := gate_point (p := T.go s) hn hg
    exact ⟨s,hs,hg,heq ▸ forced_open he hb hc ⟨ha.1.trans hs.1,hs.2⟩ (Ioo_subset_Icc_self ht)⟩
  induction m with
  | zero =>
    obtain ⟨s,hs,hg,hx⟩ := hit 0 hm 0 ⟨le_rfl,T.nonneg⟩ (by rw [T.start,zero_gauge];norm_num)
    exact ⟨s,hs,hg,hx,by simpa using mul_nonneg hv hs.1⟩
  | succ n ih =>
    obtain ⟨a,ha,hg,hx,hb'⟩ := ih (by omega)
    obtain ⟨s,hs,hs',hy⟩ := hit (n+1) hm a ha (by rw [hg,Nat.cast_succ];linarith)
    refine ⟨s,⟨ha.1.trans hs.1,hs.2⟩,hs',hy,?_⟩
    have h := pace a s hs.1
    have h₁ := abs_sub_le (turn n) (T.go a).1 (turn (n+1))
    have h₂ := abs_sub_le (T.go a).1 (T.go s).1 (turn (n+1))
    rw [alternating,abs_sub_comm (turn n)] at h₁
    rw [Nat.cast_succ]
    linarith

theorem winding (he : Small η) (n : ℕ) (hb : fits (land (n+1) η true) d c)
    (hc : c < 412+44*η) :
    0.7 * (n:ℝ) ≤ d := by
  obtain ⟨T,hT⟩ := hb
  have pace (a s) (h : a ≤ s) : |(T.go a).1 - (T.go s).1| ≤ 1*(s-a) := by
    have hh := T.speed a s h
    unfold span at hh
    linarith [abs_nonneg ((T.go a).2-(T.go s).2)]
  obtain ⟨s,hs,_,_,hl⟩ := reach_turn (T := T) (k := n+1) (c := c) he hT hc zero_le_one pace n
    (by omega)
  rw [one_mul] at hl
  exact hl.trans hs.2

end Climb.Ring
