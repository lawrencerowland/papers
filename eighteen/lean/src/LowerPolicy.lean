import LowerCheck
import Deadlines
import Accounting

/-! A finite deterministic bettor watches the output only. For
each fresh input the output may be chosen in the most favourable
way, even with access to the entire paired past. -/
namespace Eighteen
open Classical
noncomputable section
namespace Lower

def next (r : Row) (b : Bool) := if b then r.one else r.zero
def stake (r : Row) (b : Bool) := if b then r.high else r.low

def predict (T : ℕ → Row) : List Bool → ℕ
  | [] => 0
  | x :: xs => next (T (predict T xs)) x

def bettor (T : ℕ → Row) (w : Word) := T (predict T (w.map Prod.fst))
def reading (w : Word) := run relaxed reset w
def capital (T : ℕ → Row) (w : Word) := value (bettor T w) (reading w)
def payment (T : ℕ → Row) : List Bool → ℝ
  | [] => 0
  | x :: xs => stake (T (predict T xs)) x

def best (T : ℕ → Row) (r : Row) (s : Clock) (z : Bool) : ℕ :=
  if z then whenOne r (T r.zero) (T r.one) s else whenZero r (T r.zero) (T r.one) s

variable {N : ℕ} {T : ℕ → Row} {r : Row} {s : Clock} {p : Mass} {w : Word}

theorem predict_bound (d : 0 < N) (k : Table T N) (xs : List Bool) : predict T xs < N := by
  induction xs with
  | nil => exact d
  | cons x xs ih =>
    have q := k _ ih
    simp only [meets,Bool.and_eq_true,decide_eq_true_eq] at q
    cases x
    · exact q.1.1
    · exact q.1.2

theorem valid_bettor (d : 0 < N) (k : Table T N) (xs : List Bool) :
    let r := T (predict T xs)
    valid r (T r.zero) (T r.one) = true := (Bool.and_eq_true _ _ |>.mp
      (k _ (predict_bound d k xs))).2

theorem balance (d : 0 < N) (k : Table T N) (xs : List Bool) :
    3 * payment T (false::xs) + payment T (true::xs) = 4 * (offset:ℝ) := by
  let r := T (predict T xs)
  have t : 3*r.low+r.high = 4*offset := by
    simpa only [beq_iff_eq] using (Bool.and_eq_true _ _ |>.mp (valid_bettor d k xs)).1
  change 3 * (r.low:ℝ) + r.high = _
  exact_mod_cast t

theorem price (d : 0 < N) (k : Table T N) (w : Word) (h : live 15 (reading w)) :
    3*best T (bettor T w) (reading w) false + best T (bettor T w) (reading w) true + 64
      ≤ 4*(capital T w + offset) := by
  have e := (Bool.and_eq_true _ _ |>.mp (valid_bettor d k (w.map Prod.fst))).2
  have a := checkAll_spec e (slot_limit h)
  rw [read_back h,checkState,if_pos ((liveTest_iff _ _).mpr h)] at a
  exact of_decide_eq_true a

theorem affordable (T : ℕ → Row) (r : Row) (s : Clock) (x z : Bool)
    (h : live 15 (advance s (x || z))) :
    stake r x + value (T (next r x)) (advance s (x || z)) ≤ best T r s z := by
  cases z <;> cases x
  · change r.low + value (T r.zero) (advance s false) ≤ whenZero r (T r.zero) (T r.one) s
    change live 15 (advance s false) at h
    dsimp only [whenZero]
    rw [if_pos ((liveTest_iff _ _).mpr h)]
    exact le_max_right _ _
  · change hitOne r (T r.one) s ≤ whenZero r (T r.zero) (T r.one) s
    unfold whenZero
    split
    · exact le_max_left _ _
    · exact le_rfl
  · exact le_max_right _ _
  · exact le_max_left _ _

end Lower
end
end Eighteen
