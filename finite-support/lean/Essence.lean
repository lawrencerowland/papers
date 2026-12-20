import TheoremIV

/- The range of the property quantifiers is now a parameter. No assumption
   that a property can name a world. Closure is listed explicitly below. -/
namespace Restricted
open TheoremIV

variable {D W : Type} (M : Model D W) (A : Property D W → Prop)

def Godlike (x : D) (w : W) := ∀ Y, A Y → M.P Y w → Y x w
def Essence (X : Property D W) (x : D) (w : W) :=
  X x w ∧ ∀ Y, A Y → Y x w → Entails M X Y w
def Necessary (x : D) (w : W) :=
  ∀ X, A X → Essence M A X x w → ∀ v, M.R w v → ∃ y, M.E y v ∧ X y v

def absent (Y : Property D W) : Property D W :=
  fun _ w => ¬ ∃ y, M.E y w ∧ Y y w

structure Laws : Prop where
  neg : ∀ X, A X → A (fun x v => ¬ X x v)
  meet : ∀ X Y, A X → A Y → A (fun x v => X x v ∧ Y x v)
  absence : ∀ X, A X → A (absent M X)
  g : A (Godlike M A)
  ne : A (Necessary M A)
  ax1 : ∀ w X Y, A X → A Y → M.P X w → M.P Y w → M.P (fun x v => X x v ∧ Y x v) w
  ax2a : ∀ w X, A X → (¬ M.P X w ↔ M.P (fun x v => ¬ X x v) w)
  ax2b : ∀ w X, A X → M.P X w → ∀ v, M.R w v → M.P X v
  ax3 : ∀ w, M.P (Necessary M A) w
  ax4 : ∀ w X Y, A X → A Y → M.P X w → Entails M X Y w → M.P Y w

variable (L : Laws M A)

theorem possible_instance (w : W) (X : Property D W) (a : A X) (p : M.P X w) :
    ∃ v, M.R w v ∧ ∃ y, M.E y v ∧ X y v := by
  apply Classical.byContradiction
  intro no
  apply ((L.ax2a w X a).mpr _) p
  exact L.ax4 w X _ a (L.neg X a) p fun v r x e h _ => no ⟨v,r,x,e,h⟩

-- At a witness with NE and an essence, no positive property can be absent.
theorem present (w : W) (x : D) (ne : Necessary M A x w)
    (has : ∃ X, A X ∧ Essence M A X x w) (Y : Property D W) (ay : A Y) (p : M.P Y w) :
    ∃ y, M.E y w ∧ Y y w := by
  apply Classical.byContradiction
  intro no
  obtain ⟨X,ax,ess⟩ := has
  obtain ⟨v,r,y,e,hy⟩ := possible_instance M A L w Y ay p
  obtain ⟨z,ez,hz⟩ := ne X ax ess v r
  exact ess.2 _ (L.absence Y ay) no v r z ez hz ⟨y,e,hy⟩

-- If everybody on a finite list is missing something, one admitted
-- positive property excludes every existing person on the list.
theorem misses (w : W) (no : ¬ ∃ y, M.E y w ∧ Godlike M A y w) (xs : List D) :
    ∃ Y, A Y ∧ M.P Y w ∧ ∀ x, x ∈ xs → M.E x w → ¬ Y x w := by
  induction xs with
  | nil => exact ⟨_, L.ne, L.ax3 w, by simp⟩
  | cons x xs ih =>
    obtain ⟨Y,a,p,bad⟩ := ih
    by_cases ex : M.E x w
    · have missed : ∃ X, A X ∧ M.P X w ∧ ¬ X x w := by
        apply Classical.byContradiction
        intro h
        exact no ⟨x,ex,fun X b q => Classical.byContradiction fun u => h ⟨X,b,q,u⟩⟩
      obtain ⟨X,b,q,u⟩ := missed
      refine ⟨_,L.meet X Y b a,L.ax1 w X Y b a q p,?_⟩
      intro z mem ez t
      rcases List.mem_cons.mp mem with eq | m
      · subst z
        exact u t.1
      · exact bad z m ez t.2
    · refine ⟨Y,a,p,?_⟩
      intro z mem ez
      rcases List.mem_cons.mp mem with eq | m
      · subst z
        exact (ex ez).elim
      · exact bad z m ez

theorem criterion (fin : LocallyFinite M) (w : W) :
    (∃ x, M.E x w ∧ Godlike M A x w) ↔
    (∃ x, M.E x w ∧ Necessary M A x w ∧ ∃ X, A X ∧ Essence M A X x w) := by
  constructor
  · rintro ⟨x,ex,g⟩
    refine ⟨x,ex,g _ L.ne (L.ax3 w),_,L.g,g,?_⟩
    intro Y ay hy v r y _ gy
    have p : M.P Y w := Classical.byContradiction fun n =>
      g _ (L.neg Y ay) ((L.ax2a w Y ay).mp n) hy
    exact gy Y ay (L.ax2b w Y ay p v r)
  · rintro ⟨x,_,ne,ess⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨l,cover⟩ := fin w
    obtain ⟨Y,a,p,bad⟩ := misses M A L w no l
    obtain ⟨y,e,h⟩ := present M A L w x ne ess Y a p
    exact bad y (cover y e) e h

theorem possible_criterion (fin : LocallyFinite M) (w : W) :
    (∃ v, M.R w v ∧ ∃ x, M.E x v ∧ Godlike M A x v) ↔
    (∃ v, M.R w v ∧ ∃ x, M.E x v ∧ Necessary M A x v ∧
      ∃ X, A X ∧ Essence M A X x v) := by
  exact exists_congr fun v => and_congr Iff.rfl (criterion M A L fin v)

end Restricted

#print axioms Restricted.criterion
#print axioms Restricted.possible_criterion
