import Detours.SurveyLimit

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Fieldwork
open Collection

/- As for the instrument in Water.Queries, a state may store the entire history.
The seed is incorporated in the initial state. In addition to a full line
of derivatives we permit exact dry sets at any level other than 400. -/
abbrev Line := ℝ → ℝ × ((j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => Plane) ℝ)

def readLine (f : Plane → ℝ) (x : ℝ) : Line :=
  fun y => (f (x,y),fun j => iteratedFDeriv ℝ j f (x,y))

abbrev Machine (S : Type) := S → Bool ⊕ (ℝ × (Line → S)) ⊕
  ({a : ℝ // a ≠ 400} × (Set Plane → S))

variable {S : Type} {Ω : Type} {G : ℕ → Plane → ℝ} {f : Plane → ℝ} {b : Bool}
  {M : Machine S} {s : S} {n m : ℕ}

def run (M : Machine S) (f : Plane → ℝ) : ℕ → S → Option Bool
  | 0,_ => none
  | n+1,s => match M s with
    | .inl b => some b
    | .inr (.inl (x,k)) => run M f n (k (readLine f x))
    | .inr (.inr (a,k)) => run M f n (k (Water.Detour.dry f a.val))

def verdict (M : Machine S) (init : Ω → S) (f : Plane → ℝ) (b : Bool) : Set Ω :=
  {seed | ∃ n, run M f n (init seed) = some b}

theorem more_time (h : run M f n s = some b) (hn : n ≤ m) : run M f m s = some b := by
  induction n generalizing m s with
  | zero => simp [run] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hl : n ≤ m := by omega
      rcases hm : M s with z | ⟨x,k⟩ | ⟨a,k⟩
      · simpa only [run,hm] using h
      · simp only [run,hm] at h ⊢
        exact ih h hl
      · simp only [run,hm] at h ⊢
        exact ih h hl

theorem exclusive (M : Machine S) (init : Ω → S) (f : Plane → ℝ) :
    Disjoint (verdict M init f true) (verdict M init f false) := by
  rw [Set.disjoint_left]
  rintro seed ⟨n,h⟩ ⟨m,h'⟩
  have hh := (more_time h (le_max_left n m)).symm.trans (more_time h' (le_max_right n m))
  contradiction

def copies (G : ℕ → Plane → ℝ) (f : Plane → ℝ) :=
  (∀ x, ∀ᶠ k in atTop, readLine (G k) x = readLine f x) ∧
  (∀ a : ℝ, a ≠ 400 → ∀ᶠ k in atTop, Water.Detour.dry (G k) a = Water.Detour.dry f a)

theorem play (h : copies G f) (M : Machine S) (n : ℕ) (s : S) :
    ∀ᶠ k in atTop, run M (G k) n s = run M f n s := by
  induction n generalizing s with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    rcases hm : M s with b | ⟨x,l⟩ | ⟨a,l⟩
    · exact Eventually.of_forall fun _ => by simp only [run,hm]
    · filter_upwards [h.1 x, ih (l (readLine f x))] with k hx hk
      simpa only [run,hm,hx] using hk
    · filter_upwards [h.2 a.val a.property, ih (l (Water.Detour.dry f a.val))] with k ha hk
      simpa only [run,hm,ha] using hk

theorem sequence (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop) :
    ∃ G, (∀ k, alternative B (G k)) ∧ copies G (Last.hill 0) := by
  obtain ⟨_,_,_,_,G,hG,_,hx,ha⟩ := smooth_limit B hB
  refine ⟨G,hG,?_,?_⟩
  · intro x
    filter_upwards [hx x] with k h
    exact funext fun y => Prod.ext (h y).1 (funext (h y).2)
  · intro a h
    filter_upwards [ha _ (abs_pos.mpr (sub_ne_zero.mpr h))] with k hk
    exact hk.2.1 a le_rfl

end Fieldwork
end Detours
