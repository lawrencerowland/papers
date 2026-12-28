import Seminorm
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

theorem slack (p : 0 ≤ a) (b : 0 < ε) :
    a^2 + (ε/2)^2/2 + (ε/2)^2/2 ≤ (a+ε/2)^2 := by
  linarith only [mul_nonneg p b.le]

/- Absolute averages, with a bound valid simultaneously at all origins. -/
theorem HK.control (a : HK μ T) (s : MeasurePreserving T μ μ)
    {F : Pick r → X → ℝ} (d : ∀ i, obs (F i)) (e : Pick r) (p : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ v : Vec r, box μ T F v L ≤ a.u r (F e) + ε := by
  induction r generalizing ε with
  | zero =>
    filter_upwards [eventually_gt_atTop (0:ℕ)] with L l v
    letI : NeZero L := ⟨l.ne'⟩
    unfold box corr
    simp only [corner_zero T F e,mean_const,a.first _ (d e)]
    exact le_add_of_nonneg_right p.le
  | succ r ih =>
    let δ := (ε/2)^2/2
    have g : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨H,h,t⟩ := a.window s (d e) r g
    letI : NeZero H := ⟨h.ne'⟩
    let C := fun (i j : Fin H) => child T F (e 0) i.val j.val
    have o : ∀ i j x, obs (C i j x) := fun _ _ _ => (d _).doubled s _ _
    have h1 : ∀ᶠ L in atTop, ∀ i j, ∀ v : Vec r, box μ T (C i j) v L ≤
        a.u r (C i j (rest e)) + δ := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      exact ih (o i j) (rest e) g
    have h2 : ∀ i j, C i j (rest e) = dbl T i.val j.val (F e) := by
      intro i j
      simp only [C,child,side,complete]
    filter_upwards [h1,slide_small H (half_pos p)] with L b l v
    letI : NeZero L := ⟨l.1.ne'⟩
    have z := a.nonneg (r+1) (F e) (d e)
    have w : mean (fun i => mean (fun j => box μ T (C i j) (rest v) L)) ≤
        (a.u (r+1) (F e)+ε/2)^2 := by
      refine (mean_mono (fun i => mean_mono (fun j => b i j (rest v)))).trans ?_
      simp only [h2,mean_add,mean_const]
      exact (add_le_add_right t δ).trans (slack z p)
    have u := box_step s d (v 0) (rest v) (e 0) (add_nonneg z (half_pos p).le) w
    rw [complete] at u
    exact u.trans (by linarith only [l.2])

end FiniteSums

#print axioms FiniteSums.slack
#print axioms FiniteSums.HK.control
