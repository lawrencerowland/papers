import IVBase
import Votes

/- Full intensions. Both the frame and the existence facts are fixed.
   The local ultrafilter, transport along edges, and principality test
   reproduce Meydanoğlu's lemma (Mixed Cardinalities, section 3).
   We give the reverse construction for a prescribed frame and domains. -/
namespace Plan
open TheoremIV Preimage

variable {D W : Type}
abbrev Edge (W : Type) := W → W → Prop
def row (r : Edge W) (e : Property D W) (w : W) : SubsetOf (D × W) :=
  fun t => r w t.2 ∧ e t.1 t.2

def read (M : Model D W) (w : W) : Family (D × W) :=
  fun p => M.P (fun x v => p (x,v)) w

structure Laws (M : Model D W) : Prop where
  conj : Ax1 M
  either : Ax2a M
  persist : Ax2b M
  larger : Ax4 M

def Sym (r : Edge W) := ∀ w v, r w v → r v w
def Refl (r : Edge W) := ∀ w, r w w
def Pairwise (r : Edge W) := ∀ w v, ∃ a, r w a ∧ r v a
def Principal {X : Type} (U : Family X) := ∃ x, U (fun y => y = x)

variable {M : Model D W}

theorem votes (a : Laws M) (w : W) : Ultra (read M w) where
  up h k := a.larger w _ _ h (fun v _ x _ => k (x,v))
  meet h j := a.conj w _ _ h j
  neg _ := (a.either w _).symm

theorem covers (a : Laws M) (w : W) : read M w (row M.R M.E w) :=
  a.larger w _ _ (votes a w).top (fun _ r _ e _ => ⟨r,e⟩)

theorem edge_iff (a : Laws M) (em : EM) {w v : W} (r : M.R w v) (X : Property D W) :
    M.P X w ↔ M.P X v := by
  refine ⟨fun h => a.persist w X h _ r,fun h => em.dne ?_⟩
  intro n
  exact (a.either v X).mpr (a.persist w _ ((a.either w X).mp n) v r) h

theorem same (a : Laws M) (em : EM) (p : Pairwise M.R) (w v : W) (X : Property D W) :
    M.P X w ↔ M.P X v := by
  obtain ⟨b,l,r⟩ := p w v
  exact (edge_iff a em l X).trans (edge_iff a em r X).symm

theorem everyRow (a : Laws M) (em : EM) (p : Pairwise M.R) (w v : W) :
    read M w (row M.R M.E v) :=
  (same a em p v w _).mp (covers a v)

theorem atOne (a : Laws M) (em : EM) (w : W) : Th4 M w ↔ Principal (read M w) := by
  have u := votes a w
  constructor
  · rintro ⟨v,r,x,_,g⟩
    refine ⟨(x,v),em.dne (fun h => ?_)⟩
    exact g _ (a.persist w _ ((u.neg _).mpr h) v r) rfl
  · rintro ⟨⟨x,v⟩,s⟩
    have m := u.meet s (covers a w)
    obtain ⟨_,rfl,r,e⟩ := u.some em m
    refine ⟨v,r,x,e,fun X h => ?_⟩
    have t : read M w (fun a => X a.1 a.2) := (edge_iff a em r _).mpr h
    obtain ⟨_,rfl,k⟩ := u.some em (u.meet s t)
    exact k

def fixed (r : Edge W) (e : Property D W) (U : Family (D × W)) : Model D W where
  R := r
  E := e
  P := fun X _ => U (fun t => X t.1 t.2)

theorem install {r : Edge W} {e : Property D W} {U : Family (D × W)}
    (u : Ultra U) (c : ∀ w, U (row r e w)) : Laws (fixed r e U) where
  conj _ _ _ h k := u.meet h k
  either _ _ := (u.neg _).symm
  persist _ _ h _ _ := h
  larger w _ _ h f :=
    u.up (u.meet (c w) h) (fun _ z => f _ z.1.1 _ z.1.2 z.2)

theorem fixed_read (r : Edge W) (e : Property D W) (U : Family (D × W)) (w : W) :
    read (fixed r e U) w = U := rfl

def permits (r : Edge W) (e : Property D W) :=
  ∃ P, Laws (⟨r,e,P⟩ : Model D W)

theorem test (em : EM) {r : Edge W} (p : Pairwise r) (e : Property D W) (w : W) :
    permits r e ↔ ∃ U, Ultra U ∧ ∀ v, U (row r e v) := by
  constructor
  · rintro ⟨P,h⟩
    exact ⟨_,votes h w,everyRow h em p w⟩
  · rintro ⟨U,u,c⟩
    exact ⟨_,install u c⟩

theorem allAgree (em : EM) {r : Edge W} (p : Pairwise r)
    (e : Property D W) (w : W) :
    (∃ P, Laws (⟨r,e,P⟩ : Model D W) ∧ Th4 (⟨r,e,P⟩ : Model D W) w) ↔
    ∃ t, ∀ v, row r e v t := by
  constructor
  · rintro ⟨P,h,g⟩
    obtain ⟨t,s⟩ := (atOne h em w).mp g
    refine ⟨t,fun v => ?_⟩
    obtain ⟨_,rfl,b⟩ := (votes h w).some em ((votes h w).meet s (everyRow h em p w v))
    exact b
  · rintro ⟨t,k⟩
    have h : Laws (fixed r e (atPoint t)) := install (principal t) k
    exact ⟨_,h,(atOne h em w).mpr ⟨t,rfl⟩⟩

end Plan

#print axioms Plan.Edge
#print axioms Plan.row
#print axioms Plan.read
#print axioms Plan.Laws
#print axioms Plan.Sym
#print axioms Plan.Refl
#print axioms Plan.Pairwise
#print axioms Plan.Principal
#print axioms Plan.votes
#print axioms Plan.covers
#print axioms Plan.edge_iff
#print axioms Plan.same
#print axioms Plan.everyRow
#print axioms Plan.atOne
#print axioms Plan.fixed
#print axioms Plan.install
#print axioms Plan.fixed_read
#print axioms Plan.permits
#print axioms Plan.test
#print axioms Plan.allAgree
