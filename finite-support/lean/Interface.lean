/-
Extracts from Björn Lindheim, A complete calculus for the ℒ-general models
of the ontological argument, checks/K18-FMAll.lean, 30 October 2026.
https://zenodo.org/records/23795768 • CC BY 4.0
https://creativecommons.org/licenses/by/4.0/

Extracted for Experiments in AI on 17 December 2026. Original declarations
and binders retained, intervening material omitted, namespace ends added.
Source line numbers (inclusive) 77–93, 126–146, 3240–3283, 3613–3616,
3755–3756, 4276, 4348–4384. The original K18 proof is not needed to check
a countermodel against these definitions. See CheckL.lean.
-/

namespace Programme.Run3.LX
inductive FTy
  | e
  | s
  | arr (a b : FTy)
  deriving DecidableEq

variable {W D : Type}

@[reducible] def Den (W D : Type) : FTy → Type
  | .e => D
  | .s => W → Prop
  | .arr a b => Den W D a → Den W D b

abbrev tp : FTy := .arr .e .s
abbrev th : FTy := .arr tp .s


inductive Var : List FTy → FTy → Type
  | zero {Γ t} : Var (t :: Γ) t
  | succ {Γ t u} : Var Γ t → Var (u :: Γ) t

inductive Tm : List FTy → FTy → Type
  | var {Γ t} : Var Γ t → Tm Γ t
  | app {Γ a b} : Tm Γ (.arr a b) → Tm Γ a → Tm Γ b
  | lam {Γ a b} : Tm (a :: Γ) b → Tm Γ (.arr a b)
  | top {Γ} : Tm Γ .s
  | bot {Γ} : Tm Γ .s
  | neg {Γ} : Tm Γ .s → Tm Γ .s
  | and {Γ} : Tm Γ .s → Tm Γ .s → Tm Γ .s
  | or {Γ} : Tm Γ .s → Tm Γ .s → Tm Γ .s
  | imp {Γ} : Tm Γ .s → Tm Γ .s → Tm Γ .s
  | box {Γ} : Tm Γ .s → Tm Γ .s
  | all {Γ} (a : FTy) : Tm (a :: Γ) .s → Tm Γ .s
  | ex {Γ} (a : FTy) : Tm (a :: Γ) .s → Tm Γ .s
  | allE {Γ} : Tm (.e :: Γ) .s → Tm Γ .s
  | exE {Γ} : Tm (.e :: Γ) .s → Tm Γ .s
  | eq {Γ} (a : FTy) : Tm Γ a → Tm Γ a → Tm Γ .s
  | pos {Γ} : Tm Γ th

structure VM (W : Type) where
  R : W → W → Prop
  C : FTy → Type
  act : C .e → W → Prop
  pr : C .s → W → Prop
  pr_inj : ∀ p q : C .s, pr p = pr q → p = q
  ap : {a b : FTy} → C (.arr a b) → C a → C b
  ap_ext : ∀ {a b : FTy} (f g : C (.arr a b)), (∀ x, ap f x = ap g x) → f = g
  P : C th

@[reducible] def VEnv (M : VM W) : List FTy → Type
  | [] => Unit
  | t :: Γ => M.C t × VEnv M Γ

def Var.vget (M : VM W) : {Γ : List FTy} → {t : FTy} → Var Γ t → VEnv M Γ → M.C t
  | _, _, .zero, ρ => ρ.1
  | _, _, .succ i, ρ => Var.vget M i ρ.2

structure LGen (M : VM W) where
  ev : {Γ : List FTy} → {t : FTy} → Tm Γ t → VEnv M Γ → M.C t
  var : ∀ {Γ t} (i : Var Γ t) (ρ : VEnv M Γ), ev (.var i) ρ = i.vget M ρ
  app : ∀ {Γ a b} (F : Tm Γ (.arr a b)) (x : Tm Γ a) (ρ : VEnv M Γ),
    ev (.app F x) ρ = M.ap (ev F ρ) (ev x ρ)
  lam : ∀ {Γ a b} (t : Tm (a :: Γ) b) (ρ : VEnv M Γ) (x : M.C a), M.ap (ev (.lam t) ρ) x = ev t (x, ρ)
  top : ∀ {Γ} (ρ : VEnv M Γ) w, M.pr (ev .top ρ) w ↔ True
  bot : ∀ {Γ} (ρ : VEnv M Γ) w, M.pr (ev .bot ρ) w ↔ False
  neg : ∀ {Γ} (x : Tm Γ .s) (ρ : VEnv M Γ) w, M.pr (ev (.neg x) ρ) w ↔ ¬ M.pr (ev x ρ) w
  and : ∀ {Γ} (x y : Tm Γ .s) (ρ : VEnv M Γ) w,
    M.pr (ev (.and x y) ρ) w ↔ (M.pr (ev x ρ) w ∧ M.pr (ev y ρ) w)
  or : ∀ {Γ} (x y : Tm Γ .s) (ρ : VEnv M Γ) w,
    M.pr (ev (.or x y) ρ) w ↔ (M.pr (ev x ρ) w ∨ M.pr (ev y ρ) w)
  imp : ∀ {Γ} (x y : Tm Γ .s) (ρ : VEnv M Γ) w,
    M.pr (ev (.imp x y) ρ) w ↔ (M.pr (ev x ρ) w → M.pr (ev y ρ) w)
  box : ∀ {Γ} (x : Tm Γ .s) (ρ : VEnv M Γ) w, M.pr (ev (.box x) ρ) w ↔ ∀ v, M.R w v → M.pr (ev x ρ) v
  all : ∀ {Γ} (a : FTy) (b : Tm (a :: Γ) .s) (ρ : VEnv M Γ) w,
    M.pr (ev (.all a b) ρ) w ↔ ∀ x : M.C a, M.pr (ev b (x, ρ)) w
  ex : ∀ {Γ} (a : FTy) (b : Tm (a :: Γ) .s) (ρ : VEnv M Γ) w,
    M.pr (ev (.ex a b) ρ) w ↔ ∃ x : M.C a, M.pr (ev b (x, ρ)) w
  allE : ∀ {Γ} (b : Tm (.e :: Γ) .s) (ρ : VEnv M Γ) w,
    M.pr (ev (.allE b) ρ) w ↔ ∀ y : M.C .e, M.act y w → M.pr (ev b (y, ρ)) w
  exE : ∀ {Γ} (b : Tm (.e :: Γ) .s) (ρ : VEnv M Γ) w,
    M.pr (ev (.exE b) ρ) w ↔ ∃ y : M.C .e, M.act y w ∧ M.pr (ev b (y, ρ)) w
  eq : ∀ {Γ} (a : FTy) (x y : Tm Γ a) (ρ : VEnv M Γ) w, M.pr (ev (.eq a x y) ρ) w ↔ ev x ρ = ev y ρ
  pos : ∀ {Γ} (ρ : VEnv M Γ), ev .pos ρ = M.P

/-- `φ` holds in every v4 𝓛-general model (nonempty domain of individuals) of `T`. -/
def ValidV4 (T : Tm [] .s → Prop) (φ : Tm [] .s) : Prop :=
  ∀ (W : Type) (M : VM W) (L : LGen M), Nonempty (M.C .e) →
    (∀ ψ, T ψ → ∀ w, M.pr (L.ev ψ ()) w) → ∀ w, M.pr (L.ev φ ()) w

end Programme.Run3.LX
namespace Programme.Run3.SepV2
open Programme.Run3.LX

namespace V2

/-! ### Variant 2 as closed 𝓛-sentences (the encodings of `DeepK.lean`, parameters inlined) -/

abbrev x0 : Tm (t :: Γ) t := .var .zero
abbrev x1 : Tm (u :: t :: Γ) t := .var (.succ .zero)
abbrev x2 : Tm (u :: u' :: t :: Γ) t := .var (.succ (.succ .zero))
abbrev x3 : Tm (u :: u' :: u'' :: t :: Γ) t := .var (.succ (.succ (.succ .zero)))
abbrev Pos (φ : Tm Γ tp) : Tm Γ .s := .app .pos φ
abbrev iff (x y : Tm Γ .s) : Tm Γ .s := .and (.imp x y) (.imp y x)

/-- `Ax2a := ∀φ. (Pφ ∨ P(¬φ)) ∧ ¬(Pφ ∧ P(¬φ))`, `¬φ := λx. ¬ φ x`. -/
def ax2a : Tm [] .s :=
  .all tp (.and (.or (Pos x0) (Pos (.lam (.neg (.app x1 x0)))))
    (.neg (.and (Pos x0) (Pos (.lam (.neg (.app x1 x0)))))))
/-- `Ax2b := ∀φ. Pφ → □Pφ`. -/
def ax2b : Tm [] .s := .all tp (.imp (Pos x0) (.box (Pos x0)))
/-- `Ax4 := ∀φψ. Pφ → □∀ᴱx.(φx → ψx) → Pψ`. -/
def ax4 : Tm [] .s :=
  .all tp (.all tp (.imp (Pos x1) (.imp (.box (.allE (.imp (.app x2 x0) (.app x1 x0)))) (Pos x0))))
/-- Variant-2 essence of `φ` (var 1) at `x` (var 0), inside `λx.∀φ`:
`φ x ∧ ∀ψ. ψ x → □∀ᴱy. φ y → ψ y`. -/
def essT : Tm (tp :: .e :: Γ) .s :=
  .and (.app x0 x1) (.all tp (.imp (.app x0 x2) (.box (.allE (.imp (.app x2 x0) (.app x1 x0))))))
/-- `E := λx. ∀φ. Ess φ x → □∃ᴱy. φ y`; `Ax3 := P E`. -/
def eT : Tm Γ tp := .lam (.all tp (.imp essT (.box (.exE (.app x1 x0)))))
def ax3 : Tm [] .s := Pos eT
/-- Unrestricted `Ax1Gen := ∀Φ φ. (∀ψ. Φψ → Pψ) → □∀ᴱx.(φx ↔ ∀ψ. Φψ → ψx) → Pφ`. -/
def ax1Gen : Tm [] .s :=
  .all th (.all tp (.imp (.all tp (.imp (.app x2 x0) (Pos x0)))
    (.imp (.box (.allE (iff (.app x1 x0) (.all tp (.imp (.app x3 x0) (.app x0 x1))))))
      (Pos x0))))
/-- `MC := ∀p. p → □p`. -/
def mc : Tm [] .s := .all .s (.imp x0 (.box x0))
/-- `∃ᴱx. G x`, `G := λx. ∀φ. Pφ → φx`. -/
def exG : Tm [] .s := .exE (.all tp (.imp (Pos x0) (.app x0 x1)))

/-- The variant-2 theory. -/
def T2 : Tm [] .s → Prop := fun φ => φ = ax1Gen ∨ φ = ax2a ∨ φ = ax2b ∨ φ = ax3 ∨ φ = ax4

end V2
end Programme.Run3.SepV2
