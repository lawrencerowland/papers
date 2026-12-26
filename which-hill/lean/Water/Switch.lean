import Water.Around

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! A two-colour switching configuration. The points occupy distinct
horizontal rows off both axes and can be made arbitrarily close. For each prescribed
direction the points pair up along that direction with opposite colours. -/

def Matches (A : Finset ℂ) (colour : ℂ → Bool) (d : ℂ) :=
  ∃ σ : ℂ → ℂ, ∀ z ∈ A, σ z ∈ A ∧ σ (σ z) = z ∧ colour (σ z) = !colour z ∧
    ∃ t : ℝ, σ z = z + (t:ℂ) * d

structure ArrayAt (D : Finset ℂ) (θ r : ℝ) (A : Finset ℂ) (colour : ℂ → Bool) : Prop where
  zero : 0 ∈ A
  start : colour 0 = true
  small : ∀ z ∈ A, ‖z‖ < r
  off : ∀ z ∈ A, z ≠ 0 → z.re ≠ 0
  up : ∀ z ∈ A, 0 ≤ z.im
  rows : ∀ z ∈ A, ∀ w ∈ A, z.im = w.im → z = w
  match_dir : ∀ d ∈ D, Matches A colour (cis θ * d)

theorem tilt (D : Finset ℂ) (hd : ∀ d ∈ D, d ≠ 0) :
    ∃ θ : ℝ, ∀ d ∈ D, (cis θ * d).im ≠ 0 := by
  obtain ⟨u,hu⟩ := (D.finite_toSet.image (fun d => -d.im/d.re)).exists_notMem
  let β : ℂ := ⟨1,u⟩
  refine ⟨β.arg,?_⟩
  intro d h hx
  have he : (β*d).im = 0 := by
    have hm : (‖β‖:ℂ) * cis β.arg = β := Complex.norm_mul_exp_arg_mul_I β
    rw [← hm,mul_assoc,Complex.im_ofReal_mul,hx,mul_zero]
  change 1*d.im + u*d.re = 0 at he
  by_cases hr : d.re = 0
  · rw [hr] at he
    exact hd d h (Complex.ext hr (by change d.im = 0;linarith))
  exact hu ⟨d,h,(div_eq_iff hr).mpr (by linarith)⟩

theorem incline (D : Finset ℂ) (hd : ∀ d ∈ D, d ≠ 0) :
    ∃ θ : ℝ, ∀ d ∈ D, (cis θ*d).im ≠ 0 ∧ (cis θ*d).re ≠ 0 := by
  obtain ⟨θ,h⟩ := tilt (D ∪ D.image (· * Complex.I)) (by
    intro d he
    rcases Finset.mem_union.mp he with hx|hy
    · exact hd d hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    exact mul_ne_zero (hd w hw) Complex.I_ne_zero)
  refine ⟨θ,fun d he => ⟨h d (Finset.mem_union_left _ he),?_⟩⟩
  have h1 := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (· * Complex.I) he))
  rwa [← mul_assoc,Complex.mul_I_im] at h1

theorem positive_step {d : ℂ} {r : ℝ} (hd : d.im ≠ 0) (hr : 0 < r) :
    ∃ v : ℂ, 0 < v.im ∧ ‖v‖ < r/2 ∧ ∃ t : ℝ, v = (t:ℂ)*d := by
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr (by intro e;apply hd;rw [e];rfl)
  let t := r/(4*‖d‖)
  have ht : 0 < t := by unfold t;positivity
  have hm : ‖(t:ℂ)*d‖ < r/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    unfold t;field_simp;linarith
  rcases hd.lt_or_gt with h|h
  · exact ⟨-((t:ℂ)*d),by rw [Complex.neg_im,Complex.im_ofReal_mul]; exact neg_pos.mpr (mul_neg_of_pos_of_neg ht h),
      by simpa using hm,-t,by rw [Complex.ofReal_neg,neg_mul]⟩
  exact ⟨(t:ℂ)*d,by rw [Complex.im_ofReal_mul];exact mul_pos ht h,hm,t,rfl⟩

variable {A : Finset ℂ} {v d : ℂ} {colour : ℂ → Bool}

def doubled (A : Finset ℂ) (v : ℂ) := A ∪ A.image (· + v)
def paint (A : Finset ℂ) (colour : ℂ → Bool) (v z : ℂ) : Bool :=
  if z ∈ A then colour z else !(colour (z-v))

theorem cases_double {z : ℂ} (hz : z ∈ doubled A v) :
    z ∈ A ∨ ∃ x ∈ A, z = x+v := by
  rw [doubled,Finset.mem_union,Finset.mem_image] at hz
  exact hz.imp_right fun ⟨x,hx,he⟩ => ⟨x,hx,he.symm⟩

theorem original {x : ℂ} (hx : x ∈ A) (v : ℂ) : x ∈ doubled A v :=
  Finset.mem_union.mpr (Or.inl hx)
theorem shifted {x : ℂ} (hx : x ∈ A) (v : ℂ) : x+v ∈ doubled A v :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hx,rfl⟩))

def Separate (A : Finset ℂ) (v : ℂ) := ∀ x ∈ A, ∀ y ∈ A, x.im < (y+v).im

theorem apart (h : Separate A v) {x : ℂ} (hx : x ∈ A) : x+v ∉ A :=
  fun he => (lt_irrefl _ (h _ he _ hx))

theorem match_new (h : Separate A v) (t : ℝ) (ht : v = (t:ℂ)*d) :
    Matches (doubled A v) (paint A colour v) d := by
  let σ := fun z : ℂ => if z ∈ A then z+v else z-v
  have ho (x : ℂ) (hx : x ∈ A) : σ x = x+v := if_pos hx
  have hn (x : ℂ) (hx : x ∈ A) : σ (x+v) = x := by
    simp [σ,apart h hx]
  refine ⟨σ,?_⟩
  intro z hz
  rcases cases_double hz with h1|⟨x,hx,rfl⟩
  · rw [ho _ h1,hn _ h1]
    exact ⟨shifted h1 v,rfl,by simp [paint,h1,apart h h1],t,by rw [ht]⟩
  rw [hn _ hx,ho _ hx]
  exact ⟨original hx v,rfl,by simp [paint,hx,apart h hx],-t,by
    rw [Complex.ofReal_neg,neg_mul,← ht];abel⟩

theorem match_old (h : Separate A v) (hm : Matches A colour d) :
    Matches (doubled A v) (paint A colour v) d := by
  obtain ⟨σ,hσ⟩ := hm
  let τ := fun z : ℂ => if z ∈ A then σ z else σ (z-v)+v
  have ho (x : ℂ) (hx : x ∈ A) : τ x = σ x := if_pos hx
  have hn (x : ℂ) (hx : x ∈ A) : τ (x+v) = σ x+v := by simp [τ,apart h hx]
  refine ⟨τ,?_⟩
  intro z hz
  rcases cases_double hz with h1|⟨x,hx,rfl⟩
  · obtain ⟨ha,hb,hc,hd⟩ := hσ z h1
    rw [ho _ h1,ho _ ha]
    exact ⟨original ha v,hb,by simp [paint,ha,h1,hc],hd⟩
  obtain ⟨ha,hb,hc,t,he⟩ := hσ x hx
  rw [hn _ hx,hn _ ha]
  exact ⟨shifted ha v,by rw [hb],by simp [paint,apart h ha,apart h hx,hc],t,by rw [he];abel⟩


theorem array_build (D : Finset ℂ) (θ : ℝ) (hd : ∀ d ∈ D, (cis θ*d).im ≠ 0 ∧ (cis θ*d).re ≠ 0)
    (r : ℝ) (hr : 0 < r) : ∃ A colour, ArrayAt D θ r A colour := by
  induction D using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨{0},fun _ => true,by simp,rfl,?_,?_,?_,?_,?_⟩
    · simpa using hr
    · simp
    · simp
    · simp
    simp
  | @insert d D _ ih =>
    obtain ⟨v,hp,hs,t,ht⟩ := positive_step (hd d (Finset.mem_insert_self ..)).1 hr
    have hvr : v.re ≠ 0 := by
      have ht0 : t ≠ 0 := by intro h;rw [h] at ht;simp [ht] at hp
      rw [ht,Complex.re_ofReal_mul]
      exact mul_ne_zero ht0 (hd d (Finset.mem_insert_self ..)).2
    obtain ⟨A,c,h⟩ := ih (fun x hx => hd x (Finset.mem_insert_of_mem hx))
      (min (min (r/2) v.im) |v.re|) (lt_min (lt_min (by positivity) hp) (abs_pos.mpr hvr))
    have hsmall (z : ℂ) (hz : z ∈ A) : ‖z‖ < min (r/2) v.im :=
      (h.small z hz).trans_le (min_le_left ..)
    have hsep : Separate A v := by
      intro x hx y hy
      have hl := (hsmall x hx).trans_le (min_le_right ..)
      rw [Complex.add_im]
      linarith [Complex.abs_im_le_norm x,le_abs_self x.im,h.up y hy]
    refine ⟨doubled A v,paint A c v,original h.zero v,by simp [paint,h.zero,h.start],
      ?_,?_,?_,?_,?_⟩
    · intro z hz
      rcases cases_double hz with ha|⟨x,hx,rfl⟩
      · linarith [(hsmall z ha).trans_le (min_le_left ..)]
      linarith [(hsmall x hx).trans_le (min_le_left ..),norm_add_le x v]
    · intro z hz hn
      rcases cases_double hz with ha|⟨x,hx,rfl⟩
      · exact h.off z ha hn
      intro he
      rw [Complex.add_re] at he
      have hu := (Complex.abs_re_le_norm x).trans_lt
        ((h.small x hx).trans_le (min_le_right ..))
      rw [eq_neg_of_add_eq_zero_left he,abs_neg] at hu
      exact (lt_irrefl _ hu)
    · intro z hz
      rcases cases_double hz with ha|⟨x,hx,rfl⟩
      · exact h.up z ha
      rw [Complex.add_im]; exact add_nonneg (h.up x hx) hp.le
    · intro z hz w hw he
      rcases cases_double hz with ha|⟨x,hx,rfl⟩ <;>
        rcases cases_double hw with hb|⟨y,hy,rfl⟩
      · exact h.rows z ha w hb he
      · exact ((hsep _ ha _ hy).ne he).elim
      · exact ((hsep _ hb _ hx).ne he.symm).elim
      rw [Complex.add_im,Complex.add_im,add_left_inj] at he
      rw [h.rows x hx y hy he]
    intro e he
    rcases Finset.mem_insert.mp he with rfl|ho
    · exact match_new hsep t ht
    exact match_old hsep (h.match_dir e ho)

end Water.Trade
