import Robust
import HalfTurn
open FiniteSums Function Set MeasureTheory Filter
open scoped BigOperators Classical

variable {G : Tests} {r : ℕ} {A B C D : Set ℕ} {Z : Set ℕ+} {s : Tower G}
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X} {f g : X → ℝ} {ε : ℝ}

example (a : Tower G) (p : rich G r A) : systems A (r+1) := -- TEST rank
  finite_sums a p

example (a : Tower G) (p : hits C (r+1)) :
    ∃ D ∈ G r, ¬plentiful (D \ C) := -- TEST containment
  one_set a p

example (a : Tower G) (p : rich G r A) :
    large (fun y : Vec (r+1) => fs A y ∧ Injective (total y)) := -- TEST injective
  many_distinct a p

example (a : Tower G) (v : allTests G ⊆ IPtests) : abundant A ↔ everywhere G A := -- TEST orders
  all_orders a v

example (a : Tower G) (v : allTests G ⊆ IPtests) : abundant A ↔ survives A := -- TEST deletion
  survives_iff a v

example (a : Tower G) (v : allTests G ⊆ IPtests) :
    moduloZero IPtests = moduloZero (allTests G) := -- TEST dual
  modulo_eq a v

example (a : Tower G) (u : compatible G) (p : Z ∈ Feedback.dcPS) :
    IPzero Z := -- TEST q75
  question_7_5 a u p

example (a : Tower G) (u : compatible G) :
    dualIP ⊆ Feedback.dcS := -- TEST q67
  question_6_7 a u

example (a : Tower G) (u : compatible G) (p : C ∈ moduloZero IPtests) :
    posPart C ∈ Feedback.preserves Feedback.dcS := -- TEST almost
  almost_preserves a u p

example (a : Tower G) (u : compatible G) (p : Z ∈ Feedback.dcPS)
    (v : ¬plentiful B) (r : ℕ) :
    large (fun y : Vec (r+1) => fs (natural Z \ B) y ∧ Injective (total y)) := -- TEST deletion2
  dcPS_stable a u p v r

example (q : systems A r) (p : hits C r) : plentiful (A ∩ C) := -- TEST dense
  dense_hit q p

example (q : systems A r) (p : ¬plentiful B) : systems (A \ B) r := -- TEST discard
  FiniteSums.discard q p

example (w : Input G A r) (q : ∀ D ∈ G r, systems (A ∩ D) r) :
    systems A (r+1) := -- TEST induction
  w.grow q

example (a : HK μ T) (h : MeasurePreserving T μ μ)
    {F : Pick r → X → ℝ} (d : ∀ i, obs (F i)) (e : Pick r) (p : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ v : Vec r, box μ T F v L ≤ a.u r (F e) + ε := -- TEST origin
  a.control h d e p

example (a : HK μ T) (h : MeasurePreserving T μ μ)
    (d : obs f) (w : obs g) (q : obs (fun x => f x - g x))
    (z : a.u r (fun x => f x - g x) = 0) (p : 0 < ε) :
    ∀ᶠ L in atTop, ∀ v : Vec r,
      distance μ T (fun _ => f) (fun _ => g) v L ≤ ε := -- TEST characteristic
  a.replace_all h d w q z p

example (p : stages (G r) μ T g) (h : MeasurePreserving T μ μ)
    (w : posObs g) (t : 0 < ∫ x, g x ∂μ) (m : ℕ) :
    ∃ D ∈ G r, ∃ b : ℝ, 0 < b ∧ ∀ v : Vec m, fs D v →
      b ≤ corr μ T (fun _ => g) v := -- TEST factor
  p.cube h w t m

example [NeZero r] {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι]
    (h : MeasurePreserving T μ μ) (w : Word A T f) (P : ι → Prop) (Q : ι → κ → ℕ)
    (v : ε < mean (fun i => bit (P i) * ∫ x, pattern T f (Q i) x ∂μ)) :
    ∃ b : ℕ, ε ≤ mean (fun i => mean (fun t : Fin r => -- TEST single
      bit (P i ∧ ∀ j, b + t.val + Q i j ∈ A))) :=
  common_interval h w P Q v

example (b : Feedback.piecewise Z) : plentiful (natural Z) := -- TEST pieces
  sample_cover b

example (p : Z ∈ Feedback.dcPS) (q : accompanied D) :
    Z ∩ posPart D ∈ Feedback.dcPS := -- TEST compact
  retains p q

example (h : 0 < r) (t : ℝ)
    (z : (2^(r+1)-1)*ε ≤ 1/2) (y : Vec (r+1)) :
    ¬fs (arc (fun n => t * (n:ℝ)^r) (1/2) ε) y := -- TEST lower
  no_cube h t z y

example {f' : ℕ → ℝ} {b : ℝ} (d : degree r f') {y : Vec (r+1)} (p : fs (arc f' b ε) y) :
    close (f' 0) b ((2^(r+1)-1)*ε) := -- TEST depth
  empty_constraint d p

