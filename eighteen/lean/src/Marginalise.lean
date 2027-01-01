import FinitePages

/-! Taking a shorter window at either end retains exactly the
specified probabilities. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory TopologicalSpace Topology
variable {p : Mass} {out inp : Bool → ℝ} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}
variable {R : Charge}

theorem Probability.four (h : Probability R) (E : Set World) (t : ℤ)
    (B : Toss → Set World) (e : ∀ a, ∀ x, x ∈ B a ↔ x ∈ E ∧ x t = a) :
    R E = R (B (false,false)) + R (B (false,true)) +
      (R (B (true,false)) + R (B (true,true))) := by
  have pair (z : Bool) : Disjoint (B (z,false)) (B (z,true)) := by
    apply disjoint_left.mpr
    intro x a b
    have f := ((e _ _).mp a).2.symm.trans ((e _ _).mp b).2
    exact Bool.false_ne_true (congrArg Prod.snd f)
  let C := fun z : Bool => B (z,false) ∪ B (z,true)
  have f (x : World) (z : Bool) : x ∈ C z ↔ x ∈ E ∧ (x t).1 = z := by
    simp only [C,mem_union,e]
    rcases x t with ⟨u,_|_⟩ <;> simp
  have d : Disjoint (C false) (C true) := disjoint_left.mpr (fun x a b =>
    Bool.false_ne_true (((f _ _).mp a).2.symm.trans ((f _ _).mp b).2))
  have v : E = C false ∪ C true := by
    ext x;rw [mem_union,f,f];cases (x t).1 <;> simp
  rw [v,h.add _ _ d]
  exact congrArg₂ (· + ·) (h.add _ _ (pair false)) (h.add _ _ (pair true))

def projects (p : Mass) (R : Charge) (i : ℤ) (n : ℕ) :=
  ∀ w : Word, w.length = n → R (cyl i w) = p w

theorem projects.old (q : projects p R i (n+1)) (h : Law out inp p)
    (g : Probability R) : projects p R i n := by
  intro w u
  rw [g.four _ (i-w.length) (fun a => cyl i (w++[a])) (fun _ _ => cell_old)]
  have e (a : Toss) := q (w++[a]) (by simp [u])
  simp only [e]
  exact h.forget w

theorem projects.recent (q : projects p R i (n+1)) (h : Law out inp p)
    (g : Probability R) : projects p R (i-1) n := by
  intro w u
  rw [g.four _ i (fun a => cyl i (a::w)) (fun _ _ => cell_new.trans and_comm)]
  have e (a : Toss) := q (a::w) (by simp [u])
  simp only [e]
  exact both_sides h w

theorem projects.inside (h : Law out inp p) (g : Probability R)
    (q : projects p R i n) (u : j ≤ i) (k : i-j+w.length ≤ (n:ℤ)) :
    R (cyl j w) = p w := by
  induction n generalizing i with
  | zero =>
    rw [show j=i by omega]
    exact q w (by omega)
  | succ n ih =>
    by_cases t : i-j+w.length ≤ (n:ℤ)
    · exact ih (q.old h g) u t
    by_cases v : j = i
    · rw [v];exact q w (by omega)
    exact ih (q.recent h g) (by omega) (by omega)

theorem longer (h : Law out inp p) (j : ℤ) (w : Word) :
    ∀ᶠ n : ℕ in atTop, sample p n (n+n) (cyl j w) = p w := by
  filter_upwards [eventually_ge_atTop (j.natAbs+w.length)] with n r
  have a : projects p (sample p n (n+n)) n (n+n) := by
    intro v l;rw [← l];exact finite_page p n v
  exact projects.inside h (prob_sample h _ _) a (by omega) (by omega)

end Line
end
end Eighteen
