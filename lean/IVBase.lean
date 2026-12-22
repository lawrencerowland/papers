import Init

namespace TheoremIV

abbrev Property (D W : Type) := D → W → Prop

structure Model (D W : Type) where
  R : W → W → Prop
  E : Property D W
  P : Property D W → W → Prop

variable {D W : Type} (M : Model D W)

def Entails (X Y : Property D W) (w : W) :=
  ∀ v, M.R w v → ∀ x, M.E x v → X x v → Y x v

def G (x : D) (w : W) := ∀ X, M.P X w → X x w

def Ess (X : Property D W) (x : D) (w : W) :=
  X x w ∧ ∀ Y : Property D W, Y x w → Entails M X Y w

def NE (x : D) (w : W) :=
  ∀ X, Ess M X x w → ∀ v, M.R w v → ∃ y, M.E y v ∧ X y v

def Ax1 := ∀ w X Y, M.P X w → M.P Y w → M.P (fun x v => X x v ∧ Y x v) w
def Ax2a := ∀ w X, ¬ M.P X w ↔ M.P (fun x v => ¬ X x v) w
def Ax2b := ∀ w X, M.P X w → ∀ v, M.R w v → M.P X v
def Ax3 := ∀ w, M.P (NE M) w
def Ax4 := ∀ w X Y, M.P X w → Entails M X Y w → M.P Y w
def B := ∀ w v, M.R w v → M.R v w

def Th4 (w : W) := ∃ v, M.R w v ∧ ∃ x, M.E x v ∧ G M x v

end TheoremIV

#print axioms TheoremIV.Property
#print axioms TheoremIV.Model
#print axioms TheoremIV.Entails
#print axioms TheoremIV.G
#print axioms TheoremIV.Ess
#print axioms TheoremIV.NE
#print axioms TheoremIV.Ax1
#print axioms TheoremIV.Ax2a
#print axioms TheoremIV.Ax2b
#print axioms TheoremIV.Ax3
#print axioms TheoremIV.Ax4
#print axioms TheoremIV.B
#print axioms TheoremIV.Th4
