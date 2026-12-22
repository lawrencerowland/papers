import Calibration
import Stranger

/- What happens when cases are assembled into ONE model? No accessibility
   between components is needed. Agreement is checked across all copies. -/
namespace Bearer
open TheoremIV
variable {D W C : Type} (M : Model D W) (q : D → W → C)

def Flag := Scott M (Admit q)
def Returns (w : W) (c : C) := ∀ v, M.R w v → Present q M.E c v
def Stays (x : D) (w : W) := ∀ v, M.R w v → M.E x v ∧ q x v = q x w
def Alone (x : D) (w : W) :=
  ∀ v, M.R w v → ∀ y, M.E y v → q y v = q x w → y=x

theorem direct (x : D) (w : W) : Flag M q x w ↔ Returns M q w (q x w) := by
  constructor
  · intro h v t
    have k : Essence M (Admit q) (Point q (q x w)) x w :=
      ⟨rfl,fun _ a b z _ y _ e => (a y z x w e).mpr b⟩
    exact h _ (tests q (fun c => c=q x w)) k v t
  · intro f _ a k v t
    obtain ⟨y,e,l⟩ := f v t
    exact ⟨y,e,(a y v x w l).mpr k.1⟩

theorem staysEnough {x : D} {w : W} (h : Stays M q x w) : Flag M q x w :=
  (direct M q x w).mpr (fun v t => ⟨x,h v t⟩)

theorem isolation {x : D} {w : W} (a : Alone M q x w) :
    Flag M q x w ↔ Stays M q x w := by
  refine ⟨?_,staysEnough M q⟩
  intro h v t
  obtain ⟨y,e,l⟩ := (direct M q x w).mp h v t
  have k := a v t y e l
  subst y
  exact ⟨e,l⟩

def Parallel := ∀ w v, M.R w v → ∀ u, M.R w u ↔ M.R v u
def Mark (x : D) (w : W) := (q x w,Flag M q x w)

theorem nearby (p : Parallel M) {x y : D} {w v : W}
    (r : M.R w v) (e : q x w = q y v) : Flag M q x w ↔ Flag M q y v := by
  rw [direct,direct,e]
  exact ⟨fun h u a => h u ((p w v r u).mpr a),fun h u a => h u ((p w v r u).mp a)⟩

/- A single added bit suffices on clusters. The definition is recomputed
   using the NEW range, so this is not just inclusion by decree. -/
theorem once (p : Parallel M) (x : D) (w : W) :
    Flag M (Mark M q) x w ↔ Flag M q x w := by
  rw [direct, direct]
  constructor
  · intro f v t
    obtain ⟨y,e,l⟩ := f v t
    exact ⟨y,e,congrArg Prod.fst l⟩
  · intro f v t
    obtain ⟨y,e,l⟩ := f v t
    exact ⟨y,e,Prod.ext l (propext (nearby M q p t l.symm).symm)⟩

theorem onceClosed (p : Parallel M) : Admit (Mark M q) (Flag M (Mark M q)) := by
  intro x w y v s
  rw [once M q p,once M q p]
  exact iff_of_eq (congrArg Prod.snd s)

def Refines {B : Type} (r : D → W → B) :=
  ∀ x w y v, r x w = r y v → q x w = q y v

theorem leastPreserving {B : Type} (r : D → W → B) (k : Refines q r)
    (a : Admit r (Flag M r)) (s : ∀ i w, Flag M r i w ↔ Flag M q i w) :
    Refines (Mark M q) r :=
  fun x w y v e =>
    Prod.ext (k x w y v e) (propext ((s x w).symm.trans ((a x w y v e).trans (s y v))))

/- Benchmarks may be in other components. Sharing the same state implies
   agreeing on whether the subject stays actual and in that state.
   This is a constraint on prior descriptions, independent of positivity. -/
def MatchedCapacities := Admit q (Stays M q)
def Benchmarks := ∀ x w, ∃ y v, q x w = q y v ∧ Alone M q y v
def PersonalVerdict := ∀ x w, Flag M q x w ↔ Stays M q x w

theorem benchmark (power : MatchedCapacities M q) (bench : Benchmarks M q) :
    Admit q (Flag M q) ↔ PersonalVerdict M q := by
  constructor
  · intro h x w
    obtain ⟨y,v,e,t⟩ := bench x w
    exact (h x w y v e).trans ((isolation M q t).trans (power x w y v e).symm)
  · intro f x w y v e
    exact (f x w).trans ((power x w y v e).trans (f y v).symm)

def LosingWorlds := ∀ x w, ¬ Stays M q x w →
  ∃ v, M.R w v ∧ ¬ Present q M.E (q x w) v

theorem evacuation (e : Decides) : PersonalVerdict M q ↔ LosingWorlds M q := by
  constructor
  · intro h x w k
    apply e.dne
    intro n
    apply k
    exact (h x w).mp ((direct M q x w).mpr (fun v r => e.dne (fun f => n ⟨v,r,f⟩)))
  · intro t x w
    refine ⟨?_,staysEnough M q⟩
    intro h
    apply e.dne
    intro n
    obtain ⟨v,r,k⟩ := t x w n
    exact k ((direct M q x w).mp h v r)

def FullPowers (x : D) (w : W) (c : C) := ∃ v, M.R w v ∧ q x v = c
def Equipped (x : D) (w : W) := (FullPowers M q x w,q x w)

theorem equippedPower (p : Parallel M) (e : ∀ i v, M.E i v) :
    MatchedCapacities M (Equipped M q) := by
  have f : ∀ x y w v, Equipped M q x w = Equipped M q y v →
      Stays M (Equipped M q) x w → Stays M (Equipped M q) y v := by
    intro x y w v l s u a
    have k : FullPowers M q x w = FullPowers M q y v := congrArg Prod.fst l
    have b : FullPowers M q x w (q y u) := by
      rw [k]
      exact ⟨u,a,rfl⟩
    obtain ⟨z,r,t⟩ := b
    refine ⟨e y u,Prod.ext ?_ ?_⟩
    · change FullPowers M q y u = FullPowers M q y v
      funext c
      apply propext
      exact ⟨fun ⟨d,b',k'⟩ => ⟨d,(p v u a d).mpr b',k'⟩,
             fun ⟨d,b',k'⟩ => ⟨d,(p v u a d).mp b',k'⟩⟩
    · exact t.symm.trans (congrArg Prod.snd (((s z r).2).trans l))
  exact fun x w y v l => ⟨f x y w v l,f y x v w l.symm⟩

end Bearer

#print axioms Bearer.Flag
#print axioms Bearer.Returns
#print axioms Bearer.Stays
#print axioms Bearer.Alone
#print axioms Bearer.direct
#print axioms Bearer.staysEnough
#print axioms Bearer.isolation
#print axioms Bearer.Parallel
#print axioms Bearer.Mark
#print axioms Bearer.nearby
#print axioms Bearer.once
#print axioms Bearer.onceClosed
#print axioms Bearer.Refines
#print axioms Bearer.leastPreserving
#print axioms Bearer.MatchedCapacities
#print axioms Bearer.Benchmarks
#print axioms Bearer.PersonalVerdict
#print axioms Bearer.benchmark
#print axioms Bearer.LosingWorlds
#print axioms Bearer.evacuation
#print axioms Bearer.FullPowers
#print axioms Bearer.Equipped
#print axioms Bearer.equippedPower
