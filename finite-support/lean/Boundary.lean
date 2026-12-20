import Cylinders

/- A local criterion in the restricted semantics. No finite-carrier
   assumption, no object-language name for a world, no equality predicate.
   The quantifier over p in Stable only tests admitted propositions. -/
namespace Boundary
open TheoremIV Restricted
variable {D W : Type} (M : Model D W) (A : Property D W → Prop)

def Here (w : W) := ∃ x, M.E x w ∧ Godlike M A x w
def There (w : W) := ∃ v, M.R w v ∧ Here M A v
def Live (w : W) := ∃ x, M.E x w ∧ Necessary M A x w ∧
  ∃ X, A X ∧ Essence M A X x w
def Stable (w : W) :=
  ∀ p : W → Prop, A (fun _ => p) → p w → ∀ v, M.R w v → p v
def Profile (w : W) (x y : D) := ∀ X, A X → (X x w ↔ X y w)
def Shortlist (w : W) :=
  ∃ Y, A Y ∧ M.P Y w ∧ ∃ l : List D, ∀ x, M.E x w → Y x w →
    ∃ y, y ∈ l ∧ M.E y w ∧ Profile A w x y

variable (L : Laws M A)

theorem complete_at {w : W} {x : D} (g : Godlike M A x w)
    (X : Property D W) (a : A X) : X x w ↔ M.P X w := by
  refine ⟨fun h => Classical.byContradiction fun n => ?_, g X a⟩
  exact g _ (L.neg X a) ((L.ax2a w X a).mp n) h

theorem live_of_here (w : W) (h : Here M A w) : Live M A w := by
  obtain ⟨x,ex,g⟩ := h
  refine ⟨x,ex,g _ L.ne (L.ax3 w),_,L.g,g,?_⟩
  intro X a hx v r y _ gy
  exact gy X a (L.ax2b w X a ((complete_at M A L g X a).mp hx) v r)

-- This direction uses the definitions alone.
theorem stable_of_live (w : W) (h : Live M A w) : Stable M A w := by
  obtain ⟨x,_,ne,X,a,e⟩ := h
  intro p b hp v r
  obtain ⟨y,ey,hy⟩ := ne X a e v r
  exact e.2 _ b hp v r y ey hy

-- All Godlike bearers have the same admitted profile. Godlikeness itself
-- supplies a positive property, since it is admitted and borne.
theorem short_of_here (w : W) (h : Here M A w) : Shortlist M A w := by
  obtain ⟨x,ex,g⟩ := h
  refine ⟨_,L.g,(complete_at M A L g _ L.g).mp g,[x],?_⟩
  intro y _ gy
  exact ⟨x,by simp,ex,fun X a =>
    (complete_at M A L gy X a).trans (complete_at M A L g X a).symm⟩

theorem short_of_finite (w : W) (fin : ∃ l : List D, ∀ x, M.E x w → x ∈ l) :
    Shortlist M A w := by
  obtain ⟨l,f⟩ := fin
  exact ⟨_,L.ne,L.ax3 w,l,fun x e _ => ⟨x,f x e,e,fun _ _ => Iff.rfl⟩⟩

theorem here_of_short_stable (w : W) (s : Shortlist M A w) (c : Stable M A w) :
    Here M A w := by
  obtain ⟨Y,a,p,l,rep⟩ := s
  apply Classical.byContradiction
  intro no
  obtain ⟨X,b,q,bad⟩ := misses M A L w no l
  obtain ⟨v,r,x,e,hx,hy⟩ :=
    possible_instance M A L w _ (L.meet X Y b a) (L.ax1 w X Y b a q p)
  have gone : ¬ ∃ z, M.E z w ∧ X z w ∧ Y z w := by
    rintro ⟨z,ez,xz,yz⟩
    obtain ⟨y,m,ey,same⟩ := rep z ez yz
    exact bad y m ey ((same X b).mp xz)
  exact c _ (L.absence _ (L.meet X Y b a)) gone v r ⟨x,e,hx,hy⟩

theorem two_tests (w : W) :
    Here M A w ↔ Shortlist M A w ∧ Stable M A w :=
  ⟨fun h => ⟨short_of_here M A L w h,
             stable_of_live M A w (live_of_here M A L w h)⟩,
   fun h => here_of_short_stable M A L w h.1 h.2⟩

theorem nonvacuity (w : W) :
    Here M A w ↔ Shortlist M A w ∧ Live M A w :=
  ⟨fun h => ⟨short_of_here M A L w h,live_of_here M A L w h⟩,
   fun h => here_of_short_stable M A L w h.1 (stable_of_live M A w h.2)⟩

theorem transfer (w v : W) (r : M.R w v) (h : Here M A w) : Here M A v := by
  obtain ⟨x,_,g⟩ := h
  have ne := g _ L.ne (L.ax3 w)
  apply ne _ L.g _ v r
  exact ⟨g,fun X a hx u t y _ gy =>
    gy X a (L.ax2b w X a ((complete_at M A L g X a).mp hx) u t)⟩

theorem symmetric (sym : B M) (w : W) : There M A w ↔ Here M A w := by
  constructor
  · rintro ⟨v,r,h⟩
    exact transfer M A L v w (sym w v r) h
  · intro h
    obtain ⟨v,r,_⟩ := possible_instance M A L w _ L.ne (L.ax3 w)
    exact ⟨v,r,transfer M A L w v r h⟩

theorem local_collapse (sym : B M) (w : W)
    (fin : ∃ l : List D, ∀ x, M.E x w → x ∈ l) :
    There M A w ↔ Stable M A w := by
  rw [symmetric M A L sym w, two_tests M A L w]
  exact and_iff_right (short_of_finite M A L w fin)

end Boundary

#print axioms Boundary.two_tests
#print axioms Boundary.nonvacuity
#print axioms Boundary.symmetric
#print axioms Boundary.local_collapse

namespace Boundary
open TheoremIV Restricted
variable {D W : Type} (M : Model D W) (A : Property D W → Prop)
  (L : Laws M A)

def Names := ∀ x : D, A (fun y _ => y = x)
def SmallPositive (w : W) := ∃ X, A X ∧ M.P X w ∧
  ∃ l : List D, ∀ x, M.E x w → X x w → x ∈ l

theorem finite_extension (names : Names A) (w : W) :
    Shortlist M A w ↔ SmallPositive M A w := by
  constructor
  · rintro ⟨Y,a,p,l,f⟩
    refine ⟨Y,a,p,l,?_⟩
    intro x e h
    obtain ⟨y,m,_,s⟩ := f x e h
    have t : y = x := (s _ (names x)).mp rfl
    exact t ▸ m
  · rintro ⟨Y,a,p,l,f⟩
    exact ⟨Y,a,p,l,fun x e h => ⟨x,f x e h,e,fun _ _ => Iff.rfl⟩⟩

-- Stability transports the actual exemplification of every admitted property.
theorem stays (w : W) (c : Stable M A w) (X : Property D W) (a : A X)
    (h : ∃ x, M.E x w ∧ X x w) (v : W) (r : M.R w v) : ∃ y, M.E y v ∧ X y v := by
  apply Classical.byContradiction
  exact c (fun u => ¬¬ ∃ z, M.E z u ∧ X z u) (L.neg _ (L.absence X a)) (fun n => n h) v r

-- This argument names only the individual. It never names a world.
theorem all_live (names : Names A) (w : W) (c : Stable M A w) (x : D) (e : M.E x w) :
    Necessary M A x w ∧ Essence M A (fun y _ => y = x) x w := by
  refine ⟨fun X a es => stays M A L w c X a ⟨x,e,es.1⟩,rfl,?_⟩
  intro Y a h v r y ey eq
  apply Classical.byContradiction
  intro n
  have miss : ¬ ∃ z, M.E z w ∧ (z = x ∧ ¬ Y z w) := by
    rintro ⟨z,_,rfl,nz⟩
    exact nz h
  exact c _ (L.absence _ (L.meet _ _ (names x) (L.neg _ a))) miss v r ⟨y,ey,eq,n⟩

theorem live_iff (names : Names A) (w : W) : Live M A w ↔ Stable M A w := by
  refine ⟨stable_of_live M A w,fun c => ?_⟩
  have localNE : ∃ x, M.E x w ∧ Necessary M A x w := by
    apply Classical.byContradiction
    intro absentNE
    obtain ⟨v,r,y,e,h⟩ := possible_instance M A L w _ L.ne (L.ax3 w)
    exact c _ (L.absence _ L.ne) absentNE v r ⟨y,e,h⟩
  obtain ⟨x,e,ne⟩ := localNE
  exact ⟨x,e,ne,_,names x,(all_live M A L names w c x e).2⟩

theorem exact_test (sym : B M) (names : Names A) (w : W) :
    There M A w ↔ SmallPositive M A w ∧ Live M A w := by
  rw [symmetric M A L sym w, nonvacuity M A L w, finite_extension M A names w]

end Boundary

#print axioms Boundary.live_iff
#print axioms Boundary.exact_test
