import Certificate.Slack

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open Detours.Descent (Account)
namespace Route

variable {N : Ruler} {f h : Plane → ℝ} {a b c d r s α L R K M q δ : ℝ}

namespace Rulers
variable {H : Ruler} {n : ℕ} {i : Fin (n+1)} {u v : ℝ}

/-- Sample the unit octant at i/n after multiplying both coordinates by n.
A finite list of integers suffices at every resolution. -/
abbrev Code (n : ℕ) := Fin (n+1) → Fin (2*n+1)
def code (N : Ruler) (n : ℕ) : Code n := fun i =>
  ⟨⌊N.norm n i⌋₊,by
    have hi := Nat.le_of_lt_succ i.isLt
    have he : (i.val:ℝ) ≤ n := by exact_mod_cast hi
    have hv := N.upper (n:ℝ) i.val
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)] at hv
    have hu : N.norm n i.val ≤ ((2*n:ℕ):ℝ) := by push_cast;linarith
    exact Nat.lt_succ_of_le ((Nat.floor_mono hu).trans_eq (Nat.floor_natCast _))⟩

def rep (n : ℕ) (c : Code n) : Ruler := by
  classical
  exact if h : ∃ W, code W n = c then Classical.choose h else euclidean

theorem match_code (N : Ruler) (n : ℕ) : code (rep n (code N n)) n = code N n := by
  have h : ∃ W, code W n = code N n := ⟨N,rfl⟩
  rw [rep,dif_pos h]
  exact Classical.choose_spec h

def Below (N H : Ruler) (r : ℝ) := ∀ x y, N.norm x y ≤ r*H.norm x y

theorem shift (N : Ruler) (a u v : ℝ) :
    N.norm a u ≤ N.norm a v + |u-v| := by
  have h := N.triangle a v 0 (u-v)
  rwa [add_zero,add_sub_cancel, N.straight] at h

theorem at_sample (e : code N n = code H n) (i : Fin (n+1)) :
    N.norm n i.val ≤ H.norm n i.val + 1 := by
  have h : ⌊N.norm n i.val⌋₊ = ⌊H.norm n i.val⌋₊ := congrArg Fin.val (congrFun e i)
  have k := Nat.lt_floor_add_one (N.norm n i.val)
  rw [h] at k
  exact k.le.trans (add_le_add (Nat.floor_le
    ((abs_nonneg _).trans (H.horiz n i.val))) le_rfl)

theorem slice (e : code N n = code H n) (hr : (3:ℝ) ≤ n*(r-1))
    (hu : u ∈ Icc (0:ℝ) 1) : N.norm 1 u ≤ r*H.norm 1 u := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    rw [hz,zero_mul] at hr
    norm_num at hr
  let i : Fin (n+1) := ⟨⌊(n:ℝ)*u⌋₊,Nat.lt_succ_of_le
    ((Nat.floor_mono (mul_le_of_le_one_right hn.le hu.2)).trans_eq (Nat.floor_natCast _))⟩
  have hi : (i.val:ℝ) ≤ n*u := Nat.floor_le (mul_nonneg hn.le hu.1)
  have hj : (n:ℝ)*u < i.val+1 := Nat.lt_floor_add_one _
  have h₁ := shift N n (n*u) i.val
  have h₂ := shift H n i.val (n*u)
  rw [abs_sub_comm] at h₂
  rw [abs_of_nonneg (sub_nonneg.mpr hi)] at h₁ h₂
  have h₃ : (n:ℝ)*N.norm 1 u ≤ (n:ℝ)*H.norm 1 u + 3 := by
    rw [← N.scale n hn.le,← H.scale n hn.le,mul_one]
    linarith [at_sample e i]
  have hh := H.horiz 1 u
  rw [abs_one] at hh
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ H.norm 1 u by linarith)]

theorem octant (e : code N n = code H n) (hr : (3:ℝ) ≤ n*(r-1))
    (hv : 0 ≤ v) (hvu : v ≤ u) : N.norm u v ≤ r*H.norm u v := by
  rcases lt_or_eq_of_le (hv.trans hvu) with hu|hu
  · have h := slice e hr (show v/u ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg hv hu.le,(div_le_one hu).mpr hvu⟩)
    have e' := mul_le_mul_of_nonneg_left h hu.le
    rw [← N.scale u hu.le,mul_left_comm u r,← H.scale u hu.le,mul_one,
      mul_div_cancel₀ _ hu.ne'] at e'
    exact e'
  have hv' : v = 0 := le_antisymm (hvu.trans_eq hu.symm) hv
  rw [hv',N.axis,H.axis,← hu,abs_zero,mul_zero]

theorem comparable (e : code N n = code H n) (hr : (3:ℝ) ≤ n*(r-1)) :
    Below N H r := by
  intro x y
  rw [N.reflect,H.reflect]
  rcases le_total |x| |y| with h|h
  · rw [N.swap,H.swap]
    exact octant e hr (abs_nonneg _) h
  exact octant e hr (abs_nonneg _) h

theorem retime (e : Below H N r) (hr : 0 < r) (h : fitsR N f d b) :
    fitsR H f (r*d) b := by
  obtain ⟨T,ht⟩ := h
  let U : Journey H P Q (r*d) := {
    go := fun t => T.go (t/r)
    nonneg := mul_nonneg hr.le T.nonneg
    start := by rw [zero_div,T.start]
    stop := by rw [mul_div_cancel_left₀ _ hr.ne',T.stop]
    inside := fun t => T.inside _
    speed := by
      intro s t hst
      apply (e _ _).trans
      apply (mul_le_mul_of_nonneg_left (T.speed (s/r) (t/r)
        (div_le_div_of_nonneg_right hst hr.le)) hr.le).trans
      rw [← sub_div,mul_div_cancel₀ _ hr.ne'] }
  have m : MapsTo (fun t : ℝ => t/r) (Icc 0 (r*d)) (Icc 0 d) := by
    intro t hh
    exact ⟨div_nonneg hh.1 hr.le,(div_le_iff₀' hr).mpr hh.2⟩
  exact ⟨U,ht.pull U.nonneg m (fun _ _ _ _ hst => div_le_div_of_nonneg_right hst hr.le)⟩

end Rulers
end Route
