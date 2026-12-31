import WordAction

/-! Minimality among all nonempty right ideals. -/
namespace Inside.RightSide
noncomputable section
open Set Function Filter Classical
attribute [local instance] Ultrafilter.addSemigroup


def rightIdeal (R : Set Beta) :=
  R.Nonempty ∧ ∀ p ∈ R, ∀ q : Beta, p+q ∈ R

def minimalRight (R : Set Beta) :=
  rightIdeal R ∧ ∀ M, rightIdeal M → M ⊆ R → M = R

def hyper (A : Days) :=
  ∃ R, minimalRight R ∧ ∀ p ∈ R, p+p=p → A ∈ p

variable {R L : Set Beta} {p q : Beta}

theorem factor (l : minimalLeft L) (r : p ∈ L) (e : p+p=p) (q : Beta) :
    ∃ v : Beta, p+q+v=p := by
  let x := p+q+p
  have y : x ∈ L := l.1.2 _ _ r
  have d : p+x=x := by dsimp [x];simp only [←add_assoc,e]
  obtain ⟨s,a⟩ := show p ∈ Set.range (· + x) by rw [fill l y];exact r
  change s+x=p at a
  let t := p+s+p
  have b : t+x=p := by dsimp [t];rw [add_assoc,d,add_assoc,a,e]
  have h : t ∈ L := l.1.2 _ _ r
  obtain ⟨z,g⟩ := show p ∈ Set.range (· + t) by rw [fill l h];exact r
  change z+t=p at g
  have right_unit_left : p+t=t := by dsimp [t];simp only [←add_assoc,e]
  have w : x+t=p := calc
    x+t = p+x+t := by rw [d]
    _ = (z+t)+x+t := by rw [g]
    _ = z+(t+x)+t := by rw [add_assoc z t x]
    _ = z+p+t := by rw [b]
    _ = p := by rw [add_assoc,right_unit_left,g]
  exact ⟨p+t,by rw [←add_assoc];exact w⟩

theorem from_left (l : minimalLeft L) (r : p ∈ L) (e : p+p=p) :
    minimalRight (Set.range (fun q => p+q)) := by
  constructor
  · refine ⟨⟨_,p,rfl⟩,?_⟩
    rintro _ ⟨q,rfl⟩ w
    exact ⟨q+w,(add_assoc _ _ _).symm⟩
  intro M m h
  obtain ⟨w,u⟩ := m.1
  obtain ⟨q,rfl⟩ := h u
  obtain ⟨v,b⟩ := factor l r e q
  have g := m.2 _ u v
  rw [b] at g
  exact Subset.antisymm h (Set.range_subset_iff.mpr (fun y => m.2 _ g y))

theorem right_exists : ∃ R, minimalRight R := by
  obtain ⟨L,_,l⟩ := choose_minimal (L:=univ) ⟨⟨pure 1,trivial⟩,by simp⟩
  obtain ⟨p,r,e⟩ := take_idempotent l
  exact ⟨_,from_left l r e⟩

theorem all_right {A : Days} (g : ∀ p : Beta, p+p=p → A ∈ p) : hyper A := by
  obtain ⟨R,h⟩ := right_exists
  exact ⟨R,h,fun p _ => g p⟩

end
end Inside.RightSide

#print axioms Inside.RightSide.factor
#print axioms Inside.RightSide.from_left
#print axioms Inside.RightSide.right_exists
#print axioms Inside.RightSide.all_right
