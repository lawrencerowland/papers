import Control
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

/- Replacing one corner and then all corners. -/
def blend (S : Finset (Pick r)) (f g : X → ℝ) (i : Pick r) := if i ∈ S then f else g
def exchange (S : Finset (Pick r)) (e : Pick r) (f g : X → ℝ) (i : Pick r) :=
  if i = e then (fun x => f x - g x) else blend S f g i

theorem blend_obs (S : Finset (Pick r)) (d : obs f) (w : obs g) (i : Pick r) :
    obs (blend S f g i) := by unfold blend; split <;> assumption

theorem change_corner {S : Finset (Pick r)} {e : Pick r} (p : e ∉ S)
    (T : X → X) (f g : X → ℝ) (v : Vec r) (x : X) :
    corner T (blend (insert e S) f g) v x - corner T (blend S f g) v x =
    corner T (exchange S e f g) v x := by
  let w := fun (F : Pick r → X → ℝ) i => F i (T^[total v i] x)
  let q := fun (F : Pick r → X → ℝ) => ∏ i ∈ Finset.univ.erase e, w F i
  have a : ∀ F, corner T F v x = w F e * q F :=
    fun F => (Finset.mul_prod_erase _ (w F) (Finset.mem_univ e)).symm
  have b : q (blend (insert e S) f g) = q (blend S f g) := by
    apply Finset.prod_congr rfl
    intro i h
    have u := (Finset.mem_erase.mp h).1
    simp [w,blend,u]
  have c : q (exchange S e f g) = q (blend S f g) := by
    apply Finset.prod_congr rfl
    intro i h
    have u := (Finset.mem_erase.mp h).1
    simp [w,exchange,u]
  rw [a,a,a,b,c,←sub_mul]
  simp [w,exchange,blend,p]

theorem change_corr (s : MeasurePreserving T μ μ) (d : obs f) (w : obs g)
    {S : Finset (Pick r)} {e : Pick r} (p : e ∉ S) (v : Vec r) :
    corr μ T (blend (insert e S) f g) v - corr μ T (blend S f g) v =
      corr μ T (exchange S e f g) v := by
  unfold corr
  rw [←integral_sub (corner_obs s (blend_obs _ d w) _ |>.int μ)
    (corner_obs s (blend_obs _ d w) _ |>.int μ)]
  simp_rw [change_corner p]

def distance (μ : Measure X) (T : X → X) (F G : Pick r → X → ℝ) (v : Vec r) (L : ℕ) :=
  mean (fun t : Sample r L => |corr μ T F (shift v t) - corr μ T G (shift v t)|)

theorem triangle {F G J : Pick r → X → ℝ} {v : Vec r}
    (a : distance μ T F G v L ≤ ε/2) (b : distance μ T G J v L ≤ ε/2) :
    distance μ T F J v L ≤ ε := by
  have p := add_le_add a b
  unfold distance at p
  rw [←mean_add,add_halves] at p
  exact (mean_mono (fun _ => abs_sub_le _ _ _)).trans p

theorem HK.replace_on (a : HK μ T) (s : MeasurePreserving T μ μ)
    (d : obs f) (w : obs g) (q : obs (fun x => f x - g x))
    (z : a.u r (fun x => f x - g x) = 0) (S : Finset (Pick r)) (p : 0 < ε) :
    ∀ᶠ L in atTop, ∀ v : Vec r,
      distance μ T (blend S f g) (fun _ => g) v L ≤ ε := by
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards [eventually_gt_atTop (0:ℕ)] with L l v
    letI : NeZero L := ⟨l.ne'⟩
    have b : blend (∅ : Finset (Pick r)) f g = fun _ => g := by
      funext i
      simp [blend]
    simp only [distance,b,sub_self,abs_zero,mean_const,p.le]
  | @insert i S n ih =>
    have b : ∀ j, obs (exchange S i f g j) := by
      intro j
      unfold exchange
      split
      · exact q
      exact blend_obs S d w j
    have t := a.control s b i (half_pos p)
    rw [show exchange S i f g i = (fun x => f x - g x) by simp [exchange],z,zero_add] at t
    filter_upwards [t,ih (half_pos p)] with L m l v
    refine triangle ?_ (l v)
    simp only [distance,change_corr s d w n]
    exact m v

theorem HK.replace_all (a : HK μ T) (s : MeasurePreserving T μ μ)
    (d : obs f) (w : obs g) (q : obs (fun x => f x - g x))
    (z : a.u r (fun x => f x - g x) = 0) (p : 0 < ε) :
    ∀ᶠ L in atTop, ∀ v : Vec r,
      distance μ T (fun _ => f) (fun _ => g) v L ≤ ε := by
  have b : blend (Finset.univ : Finset (Pick r)) f g = fun _ => f := by
    funext i
    simp [blend]
  rw [←b]
  exact a.replace_on s d w q z _ p

end FiniteSums

#print axioms FiniteSums.blend_obs
#print axioms FiniteSums.change_corner
#print axioms FiniteSums.change_corr
#print axioms FiniteSums.triangle
#print axioms FiniteSums.HK.replace_on
#print axioms FiniteSums.HK.replace_all
