import Syntax
/- The binary axioms of GoedelAx1Gen.thy, using Scott's repaired essence
   in BaseDefs.thy (arXiv:2608.07578v4). No generalized conjunction.
   Interpret the formulae in the typed model of Syntax.lean. -/
namespace Punctured.Binary
open Punctured Cylinders Expr

variable {Γ : List Ty}
abbrev Formula (Γ : List Ty) := Expr Γ .s
abbrev Attr (Γ : List Ty) := Expr Γ att
def imp := @Expr.pointwise Γ (fun p q => p → q)
def both := @Expr.pointwise Γ And
def iffB := @Expr.pointwise Γ Iff
def pos (X : Attr Γ) := app P X
def entails (X Y : Attr Γ) : Formula Γ :=
  box (all .e (imp (actual last) (imp (app (up X) last) (app (up Y) last))))
def instanceOf (X : Attr Γ) : Formula Γ :=
  neg (all .e (neg (both (actual last) (app (up X) last))))
def gl : Attr Γ :=
  lam (all att (imp (pos last) (app last (up last))))
def ess (X : Attr Γ) (x : Expr Γ .e) : Formula Γ :=
  both (app X x) (all att (imp (app last (up x)) (entails (up X) last)))
def ne : Attr Γ :=
  lam (all att (imp (ess last (up last)) (box (instanceOf last))))
def ax1 : Formula [] := all att (all att
  (imp (both (pos (up last)) (pos last))
    (pos (lam (both (app (up (up last)) last) (app (up last) last))))))
def ax2a : Formula [] := all att
  (iffB (neg (pos last)) (pos (lam (neg (app (up last) last)))))
def ax2b : Formula [] := all att (imp (pos last) (box (pos last)))
def ax3 : Formula [] := pos ne
def ax4 : Formula [] := all att (all att
  (imp (both (pos (up last)) (entails (up last) last)) (pos last)))
def th4 : Formula [] := neg (box (neg (instanceOf gl)))
def collapse : Formula [] := all .s (imp last (box last))
def strict : Attr Γ :=
  lam (both (app ne last)
    (neg (all att (neg (ess last (up last))))))
def strictAx : Formula [] := pos strict

-- The instance of Ax1Gen obtained by taking Z = P and X = G.
-- Pos Z is trivial. G is their conjunction over actual individuals.
def allCase : Formula [] :=
  imp (both (all att (imp (pos last) (pos last)))
    (box (all .e (imp (actual last)
      (iffB (app gl last)
        (all att (imp (pos last) (app last (up last)))))))))
    (pos gl)
def frameB : Formula [] :=
  all .s (imp last (box (neg (box (neg last)))))
def atW (p : Formula []) (w : World) := eval p () w

set_option maxRecDepth 5000

theorem meet_at (w : World) : atW ax1 w := by
  change ∀ X Y : Attribute.car, Pos (trace X) ∧ Pos (trace Y) →
    Pos (fun v => trace X v ∧ trace Y v)
  exact fun _ _ h => meet h.1 h.2

theorem decide_at (w : World) : atW ax2a w := by
  change ∀ X : Attribute.car, ¬ Pos (trace X) ↔ Pos (fun v => ¬ trace X v)
  exact fun X => (complement (p := trace X) (X.val ()).property).symm

theorem rigid_at (w : World) : atW ax2b w := by
  change ∀ X : Attribute.car, Pos (trace X) → ∀ _ : World, Pos (trace X)
  exact fun _ h _ => h

theorem upward_at (w : World) : atW ax4 w := by
  change ∀ X Y : Attribute.car, Pos (trace X) ∧
    (∀ v : World, ∀ _ : Unit, True → trace X v → trace Y v) → Pos (trace Y)
  exact fun _ _ h => Cylinders.up h.1 (fun v => h.2 v () trivial)

theorem none (w : World) (F : Attribute.car) : ¬
    (trace F w ∧ ∀ Q : Attribute.car, trace Q w →
      ∀ v : World, ∀ _ : Unit, True → trace F v → trace Q v) := by
  intro good
  apply noEssence w (p := trace F) (F.val ()).property
  refine ⟨good.1,?_⟩
  intro p a h v t
  exact good.2 (realize ⟨p,a⟩) h v () trivial t

theorem necessary_at (w : World) : atW ax3 w := by
  change Pos (fun u => ∀ F : Attribute.car,
    (trace F u ∧ ∀ Q : Attribute.car, trace Q u →
      ∀ v : World, ∀ _ : Unit, True → trace F v → trace Q v) →
    ∀ v : World, ¬ ∀ _ : Unit, ¬ (True ∧ trace F v))
  exact ⟨0,fun u _ F e => (none u F e).elim⟩

theorem absent_at (w : World) : ¬ atW th4 w := by
  change ¬ ¬ ∀ v : World, ¬ ¬ ∀ _ : Unit, ¬
    (True ∧ ∀ Q : Attribute.car, Pos (trace Q) → trace Q v)
  intro n
  apply n
  intro v m
  apply m
  intro _ q
  exact noG v (fun p a h => q.2 (realize ⟨p,a⟩) h)

theorem change_at (w : World) : ¬ atW collapse w := by
  change ¬ ∀ p : Space.Formula, p.val w → ∀ v : World, p.val v
  intro h
  obtain ⟨i,hi⟩ := w.property
  have g : (spike (i+1)).val i = true := h ⟨_,test i true⟩ hi (spike (i+1))
  exact Nat.ne_of_lt (Nat.lt_succ_self i) (of_decide_eq_true g)

theorem fails_strict (w : World) : ¬ atW strictAx w := by
  intro posS
  obtain ⟨u,h⟩ := possible posS
  apply h.2
  intro F
  exact none u F

theorem fails_general (w : World) : ¬ atW allCase w := by
  intro h
  have pg := h ⟨fun _ e => e,fun _ _ _ => Iff.rfl⟩
  obtain ⟨v,g⟩ := possible pg
  exact noG v (fun p a hp => g (realize ⟨p,a⟩) hp)

theorem symmetric_at (w : World) : atW frameB w :=
  fun _ h _ n => n w h

theorem worlds_infinite : ∀ n m, spike n = spike m → n = m := by
  intro n m e
  have f := congrArg (fun w : World => w.val n) e
  simpa [spike] using f

theorem countermodel :
    (∀ n m, spike n = spike m → n = m) ∧
    (∀ x y : Entity.car, x = y) ∧ (∀ w, atW (all .e (actual last)) w) ∧
    (∀ w, atW ax1 w ∧ atW ax2a w ∧ atW ax2b w ∧ atW ax3 w ∧ atW ax4 w ∧
      atW frameB w ∧ ¬ atW th4 w ∧ ¬ atW collapse w ∧
      ¬ atW strictAx w ∧ ¬ atW allCase w) :=
  ⟨worlds_infinite,fun x y => by cases x; cases y; rfl,fun _ _ => trivial,
   fun w => ⟨meet_at w,decide_at w,rigid_at w,necessary_at w,upward_at w,
     symmetric_at w,absent_at w,change_at w,fails_strict w,fails_general w⟩⟩

end Punctured.Binary

#print axioms Punctured.Binary.countermodel
