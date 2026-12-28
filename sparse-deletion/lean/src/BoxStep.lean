import Windows
import Sliding
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X} {f g : X → ℝ}

variable {H : ℕ}

def box (μ : Measure X) (T : X → X) (F : Pick r → X → ℝ) (v : Vec r) (L : ℕ) :=
  mean (fun t : Sample r L => |corr μ T F (shift v t)|)

def across (μ : Measure X) (T : X → X) (F : Pick (r+1) → X → ℝ)
    (m : ℕ) (v : Vec r) (L H : ℕ) :=
  mean (fun t : Sample r L => mean (fun j : Fin L =>
    mean (fun i : Fin H => |corr μ T F (put (m+j.val+i.val) (shift v t))|)))

theorem box_slide [NeZero L] [NeZero H] (s : MeasurePreserving T μ μ)
    {F : Pick (r+1) → X → ℝ} (d : ∀ i, obs (F i)) (m : ℕ) (v : Vec r) :
    box μ T F (put m v) L ≤ across μ T F m v L H + H/(L:ℝ) := by
  unfold box across
  rw [mean_cons]
  simp only [shift_cons]
  have z := fun (t : Sample r L) => slide (H:=H)
    (g:=fun n => |corr μ T F (put n (shift v t))|) (fun _ => abs_nonneg _)
    (fun _ => corr_le s d _) m L
  refine (mean_mono z).trans_eq ?_
  rw [mean_add,mean_const]

theorem box_square [NeZero L] [NeZero H] (s : MeasurePreserving T μ μ)
    {F : Pick (r+1) → X → ℝ} (d : ∀ i, obs (F i)) (m : ℕ) (v : Vec r) (b : Bool) :
    (across μ T F m v L H)^2 ≤ mean (fun i : Fin H =>
      mean (fun j : Fin H => box μ T (child T F b i.val j.val) v L)) := by
  let w := fun (t : Sample r L) (i j : Fin H) =>
    |corr μ T (child T F b i.val j.val) (shift v t)|
  have k : mean (fun t => mean (fun i => mean (fun j => w t i j))) =
      mean (fun i => mean (fun j => mean (fun t => w t i j))) := by
    rw [mean_switch]
    exact mean_congr fun _ => mean_switch _
  refine le_trans ?_ (le_of_eq k)
  refine (mean_sq _).trans (mean_mono fun t => ?_)
  refine (mean_sq _).trans (mean_le fun u => ?_)
  exact cube_window s d (m+u.val) (shift v t) b

theorem box_step [NeZero L] [NeZero H] (s : MeasurePreserving T μ μ)
    {F : Pick (r+1) → X → ℝ} (d : ∀ i, obs (F i)) (m : ℕ) (v : Vec r) (b : Bool)
    {a : ℝ} (p : 0 ≤ a) (z : mean (fun i : Fin H =>
      mean (fun j : Fin H => box μ T (child T F b i.val j.val) v L)) ≤ a^2) :
    box μ T F (put m v) L ≤ a + H/(L:ℝ) := by
  have t := sq_le_sq.mp ((box_square s d m v b).trans z)
  rw [abs_of_nonneg p] at t
  exact (box_slide (H:=H) (L:=L) s d m v).trans (add_le_add_right ((le_abs_self _).trans t) _)

end FiniteSums

#print axioms FiniteSums.box_slide
#print axioms FiniteSums.box_square
#print axioms FiniteSums.box_step
