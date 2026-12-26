import Detours.Ceiling

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap
abbrev Plan := ℕ → ℕ

structure Good (N : Plan) : Prop where
  many : ∀ n, 1 ≤ N n
  slow : Slow (frequency N)

def Agree (k : ℕ) (N M : Plan) : Prop := ∀ n < k, N n = M n

def Local (ε : ℝ) (f g : Plane → ℝ) : Prop :=
  ∀ p : Plane, f p ≠ g p →
    p.1 ∈ Ioo 0 ε ∧ |f p-400| < ε/2 ∧ |g p-400| < ε/2

variable {N M J : Plan} {x y ε δ : ℝ} {k b : ℕ} {f g : Plane → ℝ}

theorem Good.fixed (h : Good N) : alternatives (mountain N) 1 :=
  fixed_outcome (built h.slow) (both_sides h.many)

theorem Good.record (h : Good N) (h' : Good M) : same (mountain N) (mountain M) :=
  records (built h.slow) (built h'.slow)

theorem Agree.refl (k : ℕ) (N : Plan) : Agree k N N := fun _ _ => rfl

theorem Agree.mono (h : Agree k N M) (hb : b ≤ k) : Agree b N M :=
  fun n hn => h n (hn.trans_le hb)

theorem Agree.trans (h : Agree k N M) (h' : Agree k M J) : Agree k N J :=
  fun n hn => (h n hn).trans (h' n hn)

theorem Agree.symm (h : Agree k N M) : Agree k M N := fun n hn => (h n hn).symm

theorem frozen_col (N : Plan) (x y : ℝ) :
    mountain N (x,y) = profile3D (Last.hill (dial (frequency N) x)) ⟨x,y⟩ :=
  same_row (dial (frequency N)) (⟨x,y⟩ : ℂ)

theorem depend (he : N (cell (4*x)) = M (cell (4*x))) (y : ℝ) :
    mountain N (x,y) = mountain M (x,y) := by
  have hh : dial (frequency N) x = dial (frequency M) x := by
    unfold dial angle frequency
    rw [he]
  rw [frozen_col,frozen_col,hh]

theorem row_bound (h : mountain N (x,y) ≠ mountain M (x,y)) :
    x ∈ Ioo (0:ℝ) (1/64) ∧ mountain N (x,y) ∈ Icc (foot x) (level x) := by
  rw [frozen_col,frozen_col] at h
  obtain ⟨hn,hh⟩ := Last.limited h
  obtain ⟨hy,hx⟩ := small_bend hh
  change |y| ≤ 3/16 at hy
  change x ∈ Ioo (0:ℝ) (1/64) at hx
  have hi : x ∈ strip := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [frozen_col,small_transfer _ hn]
  refine ⟨hx,?_,below _ y hi⟩
  change foot x ≤ raw _ (y,x)
  rw [right_side _ _ hx.1.le,taper_full (by linarith : |y| ≤ 8/5),one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (extra_nonneg hi) (bump_bound _).1)

theorem local_prefix (he : 0 < ε) :
    ∃ k : ℕ, ∀ {N M : Plan}, Agree k N M → Local ε (mountain N) (mountain M) := by
  have h1 : Continuous foot := by unfold foot;fun_prop
  have h2 : Continuous level := by unfold level foot extra;fun_prop
  have hu : ∀ᶠ x : ℝ in 𝓝 0, x < ε ∧ 400-ε/2 < foot x ∧ level x < 400+ε/2 := by
    refine (eventually_lt_nhds he).and (Eventually.and ?_ ?_)
    · exact continuousAt_const.eventually_lt h1.continuousAt (by rw [base_mid];linarith)
    exact h2.continuousAt.eventually_lt continuousAt_const (by rw [pass_row];linarith)
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0) hu)
  obtain ⟨k,hk⟩ := exists_nat_gt ((4*r)⁻¹)
  refine ⟨k,?_⟩
  rintro N M hn ⟨x,y⟩ h
  obtain ⟨hx,ha,hb⟩ := row_bound h
  obtain ⟨hc,hd⟩ := (row_bound h.symm).2
  have hk' : k ≤ cell (4*x) := le_of_not_gt fun hl => h (depend (hn _ hl) y)
  have ht : (4*r)⁻¹ < (4*x)⁻¹ := hk.trans_le ((Nat.cast_le.mpr hk').trans
    (Nat.floor_le (inv_nonneg.mpr (by linarith [hx.1] : 0 ≤ 4*x))))
  have hxr : x < r := by
    have h' := (inv_lt_inv₀ (mul_pos (by norm_num) hr : 0 < 4*r)
      (by linarith [hx.1] : 0 < 4*x)).mp ht
    linarith
  obtain ⟨hl,hm,hn⟩ := hh (show x ∈ Ioo (0:ℝ) r from ⟨hx.1,hxr⟩)
  exact ⟨⟨hx.1,hl⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem Local.close (h : Local ε f g) (he : 0 < ε) (p : Plane) : |f p - g p| < ε := by
  by_cases hp : f p = g p
  · simpa only [hp,sub_self,abs_zero]
  obtain ⟨_,ha,hb⟩ := h p hp
  rw [abs_lt] at ha hb ⊢
  constructor <;> linarith

theorem Local.water (h : Local ε f g) (he : 0 < ε) {a : ℝ} (ha : ε ≤ |a-400|) :
    dry f a = dry g a := by
  ext p
  simp only [Water.Detour.dry,mem_setOf_eq]
  by_cases hp : f p = g p
  · rw [hp]
  obtain ⟨_,h₁,h₂⟩ := h p hp
  rw [abs_lt] at h₁ h₂
  rcases le_abs.mp ha with h'|h'
  · simp [show ¬a ≤ f p by linarith,show ¬a ≤ g p by linarith]
  simp [show a ≤ f p by linarith,show a ≤ g p by linarith]

theorem Local.length (h : Local ε f g) (hf : bestPass f = 400) (hg : bestPass g = 400)
    (he : 0 < ε) (hd : ε ≤ δ) : L f δ = L g δ := by
  have ht : ε ≤ |(400-δ)-400| := by rw [show 400-δ-400 = -δ by ring,abs_neg];exact hd.trans (le_abs_self _)
  simp only [L,crosses,hf,hg,h.water he ht]
end Waves
end Detours
