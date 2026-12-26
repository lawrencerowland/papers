import Detours.Quotas

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff Classical
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Pattern
open Waves Waves.Route

variable {e : ℕ → ℕ} {lead : ℕ → Bool} {i n : ℕ} {f g : Plane → ℝ} {δ : ℝ}

/-- An anchor comparison, a requested middle lead and control at
every clearance in the band. No lead is demanded at charge zero. -/
def within (u v C : ℝ) := u ≤ C*v ∧ v ≤ C*u

def atMarks (f g : Plane → ℝ) := ∀ i : ℕ,
  within (L f (slack (anchor i))) (L g (slack (anchor i))) 64

def instruction (e : ℕ → ℕ) (lead : ℕ → Bool) (f g : Plane → ℝ) :=
  ∀ i : ℕ, 0 < e i →
    if lead i then
      64*(2:ℝ)^(e i)*L g (slack (innerMark i)) ≤ L f (slack (innerMark i))
    else
      64*(2:ℝ)^(e i)*L f (slack (innerMark i)) ≤ L g (slack (innerMark i))

def overshoot (e : ℕ → ℕ) (f g : Plane → ℝ) :=
  ∀ i : ℕ, ∀ δ ∈ Icc (slack (anchor (i+1))) (slack (anchor i)),
    within (L f δ) (L g δ) (64*(2:ℝ)^(charge (e i)))

def fitted (e : ℕ → ℕ) (lead : ℕ → Bool) (f : Plane → ℝ) :=
  Last.alternatives f 1 ∧ Last.same f (Last.hill 0) ∧
  ∀ n ≥ 33, L f (slack n) ∈
    Icc ((quota e (position lead n):ℝ)/8) (7*quota e (position lead n))

theorem fit (h : sparse e) (lead : ℕ → Bool) : ∃ f, fitted e lead f := by
  obtain ⟨f,_,_,hr,hf,hx⟩ := design _ ((rising_quota e).comp (moving lead)) (ready h lead)
  refine ⟨f,hf (unbounded e lead),hr,?_⟩
  intro n hn
  obtain ⟨ha,hb⟩ := hx n hn
  have hw : (265:ℝ) ≤ quota e (position lead n) := by
    exact_mod_cast (show 265 ≤ quota e (position lead n) by
      have := least e (position lead n)
      omega)
  simp only [Function.comp_apply] at ha hb
  exact ⟨ha,by linarith⟩

theorem band_limits (h : fitted e lead f) (i : ℕ) :
    L f (slack (anchor i)) ∈ Icc ((quota e i:ℝ)/8) (7*quota e i) := by
  simpa only [at_anchor] using h.2.2 (anchor i) (by unfold anchor;omega)

theorem nearby (hf : fitted e lead f) {other : ℕ → Bool} (hg : fitted e other g) :
    atMarks f g := by
  intro i
  obtain ⟨hf₀,hf₁⟩ := band_limits hf i
  obtain ⟨hg₀,hg₁⟩ := band_limits hg i
  have hu := Nat.cast_nonneg (α:=ℝ) (quota e i)
  constructor <;> linarith

theorem step_bounds (e : ℕ → ℕ) (i : ℕ) :
    (2:ℝ)^charge (e i) * quota e i ≤ quota e (i+1) ∧
    7*(quota e (i+1):ℝ) ≤ 8*2^charge (e i)*(quota e i:ℝ) := by
  simp only [quota,step,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one]
  have h : 0 < (2:ℝ)^expense e i * 2^charge (e i) := by positivity
  have h' := mul_nonneg (Nat.cast_nonneg i) h.le
  constructor <;> linarith

theorem bounded_above (hf : fitted e lead f) {other : ℕ → Bool}
    (hg : fitted e other g) (hd : δ ∈ Icc (slack (anchor (i+1))) (slack (anchor i))) :
    L f δ ≤ 64*(2:ℝ)^charge (e i)*L g δ := by
  have h₀ := slack_pos (show 0 < anchor (i+1) by unfold anchor;omega)
  have hx := (monotone_length hf.1.1 h₀ hd.1).trans (band_limits hf (i+1)).2
  have hy := (band_limits hg i).1.trans
    (monotone_length hg.1.1 (h₀.trans_le hd.1) hd.2)
  linarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (2:ℝ)^charge (e i)),
    (step_bounds e i).2]

theorem lead_cost (hf : fitted e lead f) {other : ℕ → Bool}
    (hg : fitted e other g) (hi : 0 < e i) (h₁ : lead i = true) (h₂ : other i = false) :
    64*(2:ℝ)^e i*L g (slack (innerMark i)) ≤ L f (slack (innerMark i)) := by
  have hn : 33 ≤ innerMark i := by unfold innerMark anchor;omega
  have hx := (hf.2.2 _ hn).1
  have hy := (hg.2.2 _ hn).2
  rw [at_middle,if_pos h₁] at hx
  rw [at_middle,if_neg (by simp [h₂])] at hy
  have hq := (step_bounds e i).1
  rw [charge,if_neg hi.ne',pow_add] at hq
  norm_num at hq
  have hu : 0 ≤ (2:ℝ)^(e i) * quota e i := by positivity
  linarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (2:ℝ)^(e i))]

theorem produce (h : sparse e) (lead : ℕ → Bool) :
    ∃ f g : Plane → ℝ, Last.alternatives f 1 ∧ Last.alternatives g 1 ∧
      Last.same f (Last.hill 0) ∧ Last.same g (Last.hill 0) ∧
      atMarks f g ∧ instruction e lead f g ∧ overshoot e f g := by
  obtain ⟨f,hf⟩ := fit h lead
  obtain ⟨g,hg⟩ := fit h (fun i => !(lead i))
  refine ⟨f,g,hf.1,hg.1,hf.2.1,hg.2.1,nearby hf hg,?_,?_⟩
  · intro i hi
    split
    · rename_i hv
      exact lead_cost hf hg hi hv (by simp [hv])
    rename_i hv
    exact lead_cost hg hf hi (by simp [hv]) (by simpa using hv)
  exact fun i δ hd => ⟨bounded_above hf hg hd,bounded_above hg hf hd⟩

end Pattern
end Detours
