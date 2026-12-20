import Interface
import Binary

/- Adapt the punctured stream model of Essai 02 to the independent
   expression language, carriers, satisfaction and model certificate in
   B. Lindheim, K18-FMAll.lean, Zenodo 23795768. The external clauses
   are imported. No change to LGen or to the definitions of NE and G. -/
namespace External
open Programme.Run3.LX
open Punctured Cylinders

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def ty : FTy → Ty
  | .e => .e
  | .s => .s
  | .arr a b => .arr (ty a) (ty b)

abbrev scene : VM World where
  R := fun _ _ => True
  C := fun t => (domain (ty t)).car
  act := fun _ _ => True
  pr := fun p => p.val
  pr_inj := fun _ _ h => Subtype.eq h
  ap := fun f x => f.val x
  ap_ext := fun _ _ h => Subtype.eq (funext h)
  P := (Term.P (context [])).run ()

def params : {Γ : List FTy} → VEnv scene Γ → (context (Γ.map ty)).car
  | [], _ => ()
  | _ :: _, ρ => (params ρ.2,ρ.1)

def ref : {Γ : List FTy} → {t : FTy} → Var Γ t → Expr (Γ.map ty) (ty t)
  | _, _, .zero => .last
  | _, _, .succ i => .up (ref i)

-- In this one-individual model all individuals are actual.
-- Existentials are written in terms of negation and universal quantification.
def read : {Γ : List FTy} → {t : FTy} → Tm Γ t → Expr (Γ.map ty) (ty t)
  | _, _, .var i => ref i
  | _, _, .app f x => .app (read f) (read x)
  | _, _, .lam b => .lam (read b)
  | _, _, .top => .lift (.truth True)
  | _, _, .bot => .lift (.truth False)
  | _, _, .neg p => .neg (read p)
  | _, _, .and p q => .pointwise And (read p) (read q)
  | _, _, .or p q => .pointwise Or (read p) (read q)
  | _, _, .imp p q => .pointwise (fun a b => a → b) (read p) (read q)
  | _, _, .box p => .box (read p)
  | _, _, .all a b => .all (ty a) (read b)
  | _, _, .ex a b => .neg (.all (ty a) (.neg (read b)))
  | _, _, .allE b => .all .e (.pointwise (fun a b => a → b) (.actual .last) (read b))
  | _, _, .exE b => .neg (.all .e (.neg (.pointwise And (.actual .last) (read b))))
  | _, _, .eq _ x y => .lift (.eq (read x) (read y))
  | _, _, .pos => .P

def ev {Γ t} (p : Tm Γ t) (ρ : VEnv scene Γ) : scene.C t :=
  (denote (read p)).run (params ρ)

theorem lookup {Γ t} (i : Var Γ t) (ρ : VEnv scene Γ) :
    ev (.var i) ρ = i.vget scene ρ := by
  induction i with
  | zero => rfl
  | succ _ ih => exact ih ρ.2

theorem classical_ex {U : Type} (p : U → Prop) : (¬ ∀ x, ¬ p x) ↔ ∃ x, p x :=
  ⟨fun h => Classical.byContradiction fun k => h fun x y => k ⟨x,y⟩,
   fun ⟨x,h⟩ n => n x h⟩

def interpretation : LGen scene where
  ev := ev
  var := lookup
  app := by intros; rfl
  lam := by intros; rfl
  top := by intros; exact Iff.rfl
  bot := by intros; exact Iff.rfl
  neg := by intros; exact Iff.rfl
  and := by intros; exact Iff.rfl
  or := by intros; exact Iff.rfl
  imp := by intros; exact Iff.rfl
  box := by
    intros
    exact ⟨fun h v _ => h v,fun h v => h v trivial⟩
  all := by intros; exact Iff.rfl
  ex := by
    intro Γ a b ρ w
    exact classical_ex (fun x : scene.C a => scene.pr (ev b (x,ρ)) w)
  allE := by intros; exact Iff.rfl
  exE := by
    intro Γ b ρ w
    exact classical_ex (fun x : scene.C .e => scene.act x w ∧ scene.pr (ev b (x,ρ)) w)
  eq := by intros; exact Iff.rfl
  pos := by intros; rfl

end External
#print axioms External.interpretation

namespace External
open Programme.Run3.LX Programme.Run3.SepV2.V2
open Punctured Cylinders
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def binary : Tm [] .s :=
  .all tp (.all tp (.imp (.and (Pos x1) (Pos x0))
    (Pos (.lam (.and (.app x2 x0) (.app x1 x0))))))
def symmetry : Tm [] .s := .all .s (.imp x0 (.box (.neg (.box (.neg x0)))))
def iv : Tm [] .s := .neg (.box (.neg exG))
def onlyOne : Tm [] .s := .all .e (.all .e (.eq .e x0 x1))
def inhabited : Tm [] .s := .exE .top
def theory (p : Tm [] .s) : Prop :=
  p = binary ∨ p = ax2a ∨ p = ax2b ∨ p = ax3 ∨ p = ax4 ∨ p = symmetry ∨ p = onlyOne ∨ p = inhabited
def holds (p : Tm [] .s) (w : World) := scene.pr (interpretation.ev p ()) w

-- The independent clause for Ax2a uses exclusive disjunction.
theorem decision (w : World) : holds ax2a w := by
  change ∀ X : Attribute.car,
    (Cylinders.Pos (trace X) ∨ Cylinders.Pos (fun v => ¬ trace X v)) ∧
    ¬ (Cylinders.Pos (trace X) ∧ Cylinders.Pos (fun v => ¬ trace X v))
  intro X
  have t := complement (p := trace X) (X.val ()).property
  exact ⟨(Classical.em _).imp id t.mpr,fun h => t.mp h.2 h.1⟩

theorem upwards (w : World) : holds ax4 w := by
  change ∀ X Y : Attribute.car, Cylinders.Pos (trace X) →
    (∀ v : World, ∀ _ : Unit, True → trace X v → trace Y v) →
      Cylinders.Pos (trace Y)
  exact fun _ _ h k => Cylinders.up h (fun v => k v () trivial)

-- Reuse Lindheim's actual ax3, including his eT and essT, verbatim.
theorem satisfied (w : World) :
    holds binary w ∧ holds ax2a w ∧ holds ax2b w ∧ holds ax3 w ∧ holds ax4 w ∧
    holds symmetry w ∧ ¬ holds iv w ∧ ¬ holds mc w := by
  exact ⟨Binary.meet_at w,decision w,Binary.rigid_at w,Binary.necessary_at w,
    upwards w,Binary.symmetric_at w,Binary.absent_at w,Binary.change_at w⟩

theorem every_world (p : Tm [] .s) (hp : theory p) (w : World) : holds p w := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := satisfied w
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · change ∀ x y : Unit, y = x
    exact fun x y => by cases x; cases y; rfl
  · exact fun k => k () ⟨trivial,trivial⟩

theorem no_iv : ¬ ValidV4 theory iv := by
  intro valid
  exact Binary.absent_at (spike 0) (valid World scene interpretation ⟨()⟩ every_world (spike 0))

theorem no_mc : ¬ ValidV4 theory mc := by
  intro valid
  exact Binary.change_at (spike 0) (valid World scene interpretation ⟨()⟩ every_world (spike 0))

-- The generalized conjunction axiom is outside this theory. It fails
-- using the supplied term for positivity as its collection and G as the
-- conjunction of that collection, with the external statement verbatim.
theorem no_general (w : World) : ¬ holds ax1Gen w := by
  intro h
  have p := h scene.P ((denote (Binary.gl (Γ := []))).run ())
    (fun _ hx => hx) (fun _ _ _ => ⟨fun x => x,fun x => x⟩)
  obtain ⟨v,g⟩ := possible p
  exact noG v (fun q a hp => g (realize ⟨q,a⟩) hp)

end External
#print axioms External.no_general
#print axioms External.satisfied
#print axioms External.no_iv
#print axioms External.no_mc
