import Binary
open Cylinders

-- Each finite conjunction has a witness. No world passes all the tests.
example {p : Pred} (h : Pos p) : ∃ w, p w := possible h
example {p q : Pred} (hp : Pos p) (hq : Pos q) : Pos (fun w => p w ∧ q w) := meet hp hq
example (w : World) : ¬ (∀ p, Admitted p → Pos p → p w) := noG w

open Punctured Punctured.Binary Punctured.Expr
example :
    (∀ n m, spike n = spike m → n = m) ∧
    (∀ x y : Entity.car, x = y) ∧ (∀ w, atW (all .e (actual last)) w) ∧
    (∀ w, atW ax1 w ∧ atW ax2a w ∧ atW ax2b w ∧ atW ax3 w ∧ atW ax4 w ∧
      atW frameB w ∧ ¬ atW th4 w ∧ ¬ atW collapse w ∧ ¬ atW strictAx w ∧ ¬ atW allCase w) :=
  countermodel
