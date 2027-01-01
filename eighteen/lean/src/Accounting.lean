import Question

/-! Finite sums. Group a paired history by its output before
cancelling an output-dependent reward. -/
namespace Eighteen
open Classical
noncomputable section

variable {p r : Mass} {n : ℕ}

def branches (p : Mass) (w : Word) : ℝ :=
  p ((false,false)::w) + p ((false,true)::w) +
    (p ((true,false)::w) + p ((true,true)::w))

def total : ℕ → Mass → ℝ
  | 0, p => p []
  | n+1, p => total n (branches p)

def outputs : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => outputs n (fun xs => f (false::xs) + f (true::xs))

theorem marginal.add (xs : List Bool) (p r : Mass) :
    marginal xs (fun w => p w + r w) = marginal xs p + marginal xs r := by
  induction xs generalizing p r with
  | nil => rfl
  | cons x xs ih =>
    rw [marginal,marginal,marginal,← ih]
    congr 1;funext;ring

theorem marginal.reward (xs : List Bool) (p : Mass) (f : List Bool → ℝ) :
    marginal xs (fun w => p w * f (w.map Prod.fst)) = marginal xs p * f xs := by
  induction xs generalizing p f with
  | nil => rfl
  | cons x xs ih =>
    rw [marginal,marginal,← ih _ (fun v => f (x::v))]
    congr 1;funext w;simp [add_mul]

theorem total.grouped (n : ℕ) (p : Mass) :
    total n p = outputs n (fun xs => marginal xs p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [total,ih,outputs]
    congr 1
    funext xs
    rw [marginal,marginal,← marginal.add]
    rfl

theorem total.mono (n : ℕ) (h : ∀ w : Word, w.length = n → p w ≤ r w) :
    total n p ≤ total n r := by
  induction n generalizing p r with
  | zero => exact h [] rfl
  | succ n ih =>
    apply ih (p:=branches p) (r:=branches r)
    intro w u
    unfold branches
    apply add_le_add <;> apply add_le_add <;> apply h <;> simp [u]

theorem total.add (n : ℕ) (p r : Mass) :
    total n (fun w => p w + r w) = total n p + total n r := by
  induction n generalizing p r with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,← ih]
    congr 1;funext;unfold branches;ring

theorem total.times (n : ℕ) (p : Mass) (c : ℝ) :
    total n (fun w => p w * c) = total n p * c := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [total,total,← ih]
    congr 1;funext;unfold branches;ring

theorem total.pos (n : ℕ) (r : ∀ w, 0 ≤ p w) : 0 ≤ total n p := by
  induction n generalizing p with
  | zero => exact r _
  | succ _ ih =>
    exact ih (p:=branches p) fun _ =>
      add_nonneg (add_nonneg (r _) (r _)) (add_nonneg (r _) (r _))

theorem total.normalized (n : ℕ) (h : Law quarter quarter p) : total n p = 1 := by
  have g : branches p = p := by
    funext w
    have y := h.fresh w false
    have z := h.fresh w true
    norm_num [quarter,weight] at y z
    unfold branches;linarith
  induction n with
  | zero => exact h.unit
  | succ n ih => rw [total,g,ih]

theorem total.neutral (n : ℕ) (h : Law quarter quarter p)
    (f : List Bool → ℝ) (C : ℝ) (e : ∀ xs, 3*f (false::xs)+f (true::xs) = 4*C) :
    total (n+1) (fun w => p w * f (w.map Prod.fst)) = C := by
  have v : total n (fun w => p w * C) = C := by rw [total.times,total.normalized n h,one_mul]
  refine Eq.trans ?_ v
  rw [total.grouped,total.grouped,outputs]
  congr 1
  funext xs
  rw [marginal.reward,marginal.reward,h.iid,h.iid,product,product]
  have c : marginal xs (fun w => p w * C) = product quarter xs * C :=
    (marginal.reward xs p (fun _ => C)).trans (by rw [h.iid])
  rw [c]
  norm_num [quarter,weight]
  linarith [congrArg (fun u => product quarter xs * u) (e xs)]

end
end Eighteen
