import Certificate.Bearing

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


variable {z : ℝ} {p q : Plane} {k : ℕ}

theorem mark_inside (hs : z*crossY n p < 0)
    (hg : bearing n z p = mark k) : radius p < 0.4 := by
  by_contra! hh
  have ha := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl
    (show 0 < (viewed n z p).re by rw [view_real];linarith))
  rw [bearing,outer_zero _ hh,mark] at hg
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) Real.pi_pos.le]

theorem mark_coords (hz : |z| = 1) (hg : bearing n z p = mark k) :
    |p.1-1.5| = radius p ∧ p.2 = 0 := by
  have h := congrArg (fun x : ℝ => |x|) (forced_x hz hg)
  have hr : 0 ≤ radius p := norm_nonneg _
  simp only [abs_neg,abs_mul,abs_pow,hz,abs_one,one_pow,one_mul,abs_of_nonneg hr] at h
  refine ⟨h,?_⟩
  have hr' := circle p
  rw [← h,sq_abs] at hr'
  nlinarith

theorem alternate (hz : |z| = 1) (ha : 0.2 ≤ radius p) (hb : 0.2 ≤ radius q)
    (hg : bearing n z p = mark k) (hh : bearing n z q = mark (k+1)) :
    0.4 ≤ |p.1-q.1| := by
  have hx := forced_x hz hg
  have hy := forced_x hz hh
  rw [pow_succ] at hy
  have hm : -z*(p.1-q.1) = (-1:ℝ)^k*(radius p+radius q) := by linarith
  have hu := congrArg (fun x : ℝ => |x|) hm
  simp only [abs_mul,abs_pow,abs_neg,hz,abs_one,one_pow,one_mul] at hu
  rw [hu]
  linarith [le_abs_self (radius p+radius q)]

theorem count_marks {p : ℝ → Plane} (hp : Continuous p)
    (pace : ∀ s t : ℝ, s ≤ t → |(p s).1-(p t).1| ≤ t-s)
    (hz : |z| = 1) (h0 : 0.4 ≤ radius (p 0)) (he : radius (p d) = 0.2)
    (hd : 0 ≤ d) (outside : ∀ s ∈ Icc (0:ℝ) d, 0.2 ≤ radius (p s))
    (side : ∀ s ∈ Icc (0:ℝ) d, z*crossY n (p s) < 0)
    (first : ∀ s ∈ Icc (0:ℝ) d, radius (p s) < 0.4 → (p s).2 = 0 → a ≤ s)
    (m : ℕ) (hm : m < 2*n) :
    ∃ s ∈ Icc (0:ℝ) d, bearing n z (p s) = mark m ∧ a+0.4*m ≤ s := by
  let φ := bearing n z ∘ p
  have hc : ContinuousOn φ (Icc (0:ℝ) d) :=
    fun x hx => ((bearing_cont (side _ hx)).comp hp.continuousAt).continuousWithinAt
  have endbound : angle n-π/2 ≤ φ d := by
    have h := (bearing_bounds (side d ⟨hd,le_rfl⟩)).1
    rw [inner_full _ he.le] at h
    exact h
  have hit (k : ℕ) (hk : k < 2*n) (x : ℝ) (hx : x ∈ Icc (0:ℝ) d)
      (hx' : φ x ≤ mark k) : ∃ s ∈ Icc x d, φ s = mark k := by
    have hkn : (k:ℝ)+1 ≤ 2*n := by exact_mod_cast (show k+1 ≤ 2*n by omega)
    have hb : mark k ≤ angle n-π/2 := by
      unfold mark angle
      linarith [mul_le_mul_of_nonneg_right hkn Real.pi_pos.le]
    exact intermediate_value_Icc hx.2 (hc.mono (Icc_subset_Icc_left hx.1))
      (show mark k ∈ Icc (φ x) (φ d) from ⟨hx',hb.trans endbound⟩)
  induction m with
  | zero =>
    have hv := (bearing_bounds (side 0 ⟨le_rfl,hd⟩)).2
    rw [outer_zero _ h0] at hv
    obtain ⟨s,hs,hg⟩ := hit 0 hm 0 ⟨le_rfl,hd⟩
      (by simpa only [mark,Nat.cast_zero,zero_mul] using hv)
    have hf := first _ hs (mark_inside (side s hs) hg) (mark_coords hz hg).2
    exact ⟨s,hs,hg,by simpa using hf⟩
  | succ k ih =>
    obtain ⟨t,ht,hg,hv⟩ := ih (by omega)
    obtain ⟨s,hs,hh⟩ := hit (k+1) hm t ht
      (by rw [mark_succ];change bearing n z (p t) ≤ _;rw [hg];linarith [Real.pi_pos])
    have hu : s ∈ Icc (0:ℝ) d := ⟨ht.1.trans hs.1,hs.2⟩
    have hw := (alternate hz (outside t ht) (outside s hu) hg hh).trans (pace t s hs.1)
    refine ⟨s,hu,hh,?_⟩
    rw [Nat.cast_succ]
    linarith

end Route.Gate
