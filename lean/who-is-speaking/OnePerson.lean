import FixedPlan

/- From here through the frame reductions use just one
   individual, actual everywhere. Keep symmetry explicit. -/
namespace Plan
open TheoremIV Preimage
variable {W I : Type}

abbrev Policy (W : Type) := Property Unit W → W → Prop
def one (r : Edge W) (P : Policy W) : Model Unit W := ⟨r,fun _ _ => True,P⟩
def five (r : Edge W) (P : Policy W) := Sym r ∧ Laws (one r P)
def allowed (r : Edge W) := ∃ P, five r P
def visible (r : Edge W) (x : W) := ∀ w, r w x
def unitVote (P : Policy W) (w : W) : Family W := fun p => P (fun _ => p) w
def place (U : Family W) : Policy W := fun X _ => U (X ())
def onAll (r : Edge W) (U : Family W) := Ultra U ∧ ∀ w, U (r w)
def Global (A : I → SubsetOf W) := ∃ x, ∀ i, A i x
def Satisfy (A : I → SubsetOf W) := ∃ U, Ultra U ∧ ∀ i, U (A i)

variable {r : Edge W} {P : Policy W}

theorem extracted (h : five r P) (w : W) : Ultra (unitVote P w) :=
  (votes h.2 w).pushes Prod.snd

theorem requireHere (h : five r P) (w : W) : unitVote P w (r w) :=
  h.2.larger w _ _ (extracted h w).top (fun _ rr _ _ _ => rr)

theorem required (em : EM) (p : Pairwise r) (h : five r P) (w : W) :
    onAll r (unitVote P w) :=
  ⟨extracted h w,fun v => (same h.2 em p v w _).mp (requireHere h v)⟩

theorem localAssembly (s : Sym r) (V : W → Family W) (u : ∀ w, Ultra (V w))
    (c : ∀ w, V w (r w)) (k : ∀ w v, r w v → ∀ X, V w X → V v X) :
    five r (fun X w => V w (X ())) := by
  refine ⟨s,⟨?_,?_,?_,?_⟩⟩
  · exact fun w _ _ a b => (u w).meet a b
  · exact fun w _ => ((u w).neg _).symm
  · exact fun w _ a v t => k w v t _ a
  · exact fun w _ _ a f => (u w).up ((u w).meet (c w) a)
      (fun _ z => f _ z.1 () True.intro z.2)

theorem assemble (s : Sym r) {U : Family W} (h : onAll r U) : five r (place U) :=
  localAssembly s (fun _ => U) (fun _ => h.1) h.2 (fun _ _ _ _ t => t)

theorem single (em : EM) (s : Sym r) (p : Pairwise r) (w : W) :
    allowed r ↔ Satisfy r := by
  constructor
  · rintro ⟨_,a⟩
    exact ⟨_,required em p a w⟩
  · rintro ⟨U,u,c⟩
    exact ⟨_,assemble s (U:=U) ⟨u,c⟩⟩

theorem real (em : EM) (p : Pairwise r) (h : five r P) {w : W}
    (t : Th4 (one r P) w) : Global r := by
  obtain ⟨x,_,_,_,b⟩ := t
  exact ⟨x,fun v => b (fun _ => r v) ((required em p h x).2 v)⟩

theorem canRealise (em : EM) (s : Sym r) (p : Pairwise r) (w : W) :
    (∃ P, five r P ∧ Th4 (one r P) w) ↔ Global r := by
  constructor
  · rintro ⟨P,h,g⟩
    exact real em p h g
  · rintro ⟨v,h⟩
    exact ⟨_,assemble s (U:=atPoint v) ⟨principal v,h⟩,v,h w,(),True.intro,fun _ z => z⟩

theorem equalsOnly (em : EM) (h : five r P) (a : Ax3 (one r P)) :
    ∀ w v, r w v ↔ w = v := by
  intro w v
  obtain ⟨b,g,ne⟩ := (extracted h w).some em ((extracted h w).meet
    (requireHere h w) (show unitVote P w (NE (one r P) ()) from a w))
  have ess : Ess (one r P) (fun _ y => y=b) () b := by
    refine ⟨rfl,?_⟩
    rintro Y y z _ ⟨⟩ _ eq
    exact eq.symm ▸ y
  have id : ∀ z, r b z → z=b := by
    intro z r0
    obtain ⟨_,_,q⟩ := ne _ ess z r0
    exact q
  have e := id w (h.1 _ _ g)
  subst w
  exact ⟨fun t => (id _ t).symm,fun t => t ▸ g⟩

theorem six (em : EM) :
    (∃ P, five r P ∧ Ax3 (one r P)) ↔ ∀ w v, r w v ↔ w = v := by
  constructor
  · rintro ⟨_,h,a⟩
    exact equalsOnly em h a
  · intro e
    have s : Sym r := fun w v t => (e v w).mpr ((e w v).mp t).symm
    have f := localAssembly s atPoint principal (fun w => (e w w).mpr rfl)
      (fun w v h X x => show X v from (e w v).mp h ▸ x)
    refine ⟨_,f,?_⟩
    intro w X a v t
    have t' := (e w v).mp t
    subst v
    exact ⟨(),True.intro,a.1⟩

end Plan

#print axioms Plan.Policy
#print axioms Plan.one
#print axioms Plan.five
#print axioms Plan.allowed
#print axioms Plan.visible
#print axioms Plan.unitVote
#print axioms Plan.place
#print axioms Plan.onAll
#print axioms Plan.Global
#print axioms Plan.Satisfy
#print axioms Plan.extracted
#print axioms Plan.requireHere
#print axioms Plan.required
#print axioms Plan.localAssembly
#print axioms Plan.assemble
#print axioms Plan.single
#print axioms Plan.real
#print axioms Plan.canRealise
#print axioms Plan.equalsOnly
#print axioms Plan.six
