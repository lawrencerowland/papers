import Language

/- An explicit simply typed object language. There is no world sort.
   Function types are extensional. Variables use weakening and the nearest
   binder. A free parameter is a variable supplied through the environment. -/
namespace Punctured

def context : List Ty → Space
  | [] => Space.plain Unit
  | a :: Γ => Space.pair (context Γ) (domain a)

abbrev att : Ty := .arr .e .s

inductive Expr : List Ty → Ty → Type where
  | last {Γ a} : Expr (a :: Γ) a
  | up {Γ a b} : Expr Γ a → Expr (b :: Γ) a
  | lam {Γ a b} : Expr (a :: Γ) b → Expr Γ (.arr a b)
  | app {Γ a b} : Expr Γ (.arr a b) → Expr Γ a → Expr Γ b
  | eq {Γ a} : Expr Γ a → Expr Γ a → Expr Γ .o
  | truth {Γ} : Prop → Expr Γ .o
  | bool {Γ} : (Prop → Prop → Prop) → Expr Γ .o → Expr Γ .o → Expr Γ .o
  | valid {Γ} : Expr Γ .s → Expr Γ .o
  | lift {Γ} : Expr Γ .o → Expr Γ .s
  | pointwise {Γ} : (Prop → Prop → Prop) → Expr Γ .s → Expr Γ .s → Expr Γ .s
  | neg {Γ} : Expr Γ .s → Expr Γ .s
  | box {Γ} : Expr Γ .s → Expr Γ .s
  | all {Γ} (a : Ty) : Expr (a :: Γ) .s → Expr Γ .s
  | allO {Γ} (a : Ty) : Expr (a :: Γ) .o → Expr Γ .o
  | actual {Γ} : Expr Γ .e → Expr Γ .s
  | P {Γ} : Expr Γ (.arr att .s)

open Space
def denote {Γ : List Ty} {t : Ty} : Expr Γ t → Term (context Γ) (domain t)
  | .last => Term.newest _ _
  | .up u => Term.weaken (denote u) _
  | .lam f => Term.abstract (denote f)
  | .app f u => Term.applyTo (denote f) (denote u)
  | .eq u v => Term.equality (denote u) (denote v)
  | .truth p => Term.constant _ p
  | .bool op p q => Term.truth₂ op (denote p) (denote q)
  | .valid p => Term.valid (denote p)
  | .lift p => Term.liftTruth (denote p)
  | .pointwise op p q => Term.bool₂ op (denote p) (denote q)
  | .neg p => Term.neg (denote p)
  | .box p => Term.box (denote p)
  | .all _ p => Term.all (denote p)
  | .allO _ p => Term.allTruth (denote p)
  | .actual u => Term.actual (denote u)
  | .P => Term.P _

open Cylinders
variable {Γ : List Ty} {t : Ty}
def eval (p : Expr Γ .s) (ρ : (context Γ).car) (w : World) :=
  ((denote p).run ρ).val w

theorem closed (u : Expr Γ t) (ρ : (context Γ).car) :
    ∃ n, ∀ g : Perm, Fix n g → (domain t).act g ((denote u).run ρ) = (denote u).run ρ :=
  (domain t).finite _

theorem finite_prefix (p : Expr Γ .s) (ρ : (context Γ).car) :
    Admitted (eval p ρ) := ((denote p).run ρ).property

def trace (F : Attribute.car) : Pred := (F.val ()).val

def realize (p : Formula) : Attribute.car :=
  ⟨fun _ => p,by
    obtain ⟨n,h⟩ := sigma.finite p
    exact ⟨n,fun g e _ => (h g e).symm⟩⟩

theorem exactly (p : Pred) : (∃ F : Attribute.car, trace F = p) ↔ Admitted p := by
  constructor
  · rintro ⟨F,rfl⟩
    exact (F.val ()).property
  · intro h
    exact ⟨realize ⟨p,h⟩,rfl⟩

theorem no_name (p : Expr Γ .s) (ρ : (context Γ).car) (w : World) :
    ¬ ∀ v, eval p ρ v ↔ v = w := by
  intro names
  apply noEssence w (finite_prefix p ρ)
  exact ⟨(names w).mpr rfl,fun _ _ h v e => (names v).mp e ▸ h⟩

end Punctured

#print axioms Punctured.denote
#print axioms Punctured.closed
#print axioms Punctured.finite_prefix
#print axioms Punctured.exactly
#print axioms Punctured.no_name
