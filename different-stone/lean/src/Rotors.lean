import Parity
import Instruments

/- A local device following the conventions of Bench.lean. A stone starts
   in a state p. An input g rotates its slots by h g. In a world g the
   same adjustment has been made to every stone. The proof below allows
   an arbitrary group of adjustments containing an odd permutation and
   exposing enough slots to determine a state. -/
open Equiv Equiv.Perm Finset TheoremIV Bearer
open scoped Classical
namespace Trays
namespace Rotors
open Instruments
variable {q : ℕ} {G : Type} [Group G] {C : Type}

abbrev Stone (q : ℕ) := ↥(half q 1)

def unitStone (q : ℕ) : Stone q :=
  ⟨1,(half_mem _ _).mpr sign_one⟩

theorem positive (p : Stone q) : sign p.val = 1 :=
  (half_mem _ _).mp p.property

theorem price (hq : 0 < q) :
    2 * Fintype.card (Stone q) = (q+1).factorial := by
  have e := (balanced hq).2
  unfold tray at e
  rw [card_image_of_injective _ row_injective] at e
  simpa [Stone] using e

variable (h : G →* Turn q)

def rotor : Device (Turn q) G (Fin (q+1)) :=
  ⟨fun p => p 0,fun p g => p * h g⟩

def state (p : Stone q) (u : G) : Turn q := p.val * h u

def full (p : Stone q) (u : G) := Response (rotor h) (state h p u)

theorem acts (p : Stone q) (u : G) (l : List G) :
    Run (rotor h) (state h p u) l = state h p (u * l.prod) := by
  induction l generalizing u with
  | nil => simp [Run]
  | cons g l ih =>
    have m : (rotor h).step (state h p u) g = state h p (u*g) := by
      simp [rotor,state,mul_assoc]
    rw [Run,m,ih,List.prod_cons,mul_assoc]

theorem measured (p : Stone q) (u : G) (l : List G) :
    full h p u l = state h p u (h l.prod 0) := by
  unfold full Response
  rw [acts]
  simp [rotor,state]

theorem prefix_run (p : Stone q) (u : G) (l : List G) :
    After (full h p u) l = full h p (u * l.prod) :=
  (follow (rotor h) (state h p u) l).trans
    (congrArg (Response (rotor h)) (acts h p u l))

/-- The individual menu of attainable responses is exact at every
    resolution. A common adjustment of the whole installation realizes
    each reachable response for the chosen stone. -/
theorem menu (c : Fin (q+1) → C) : ExactMenu (glass (full h) c) Replies := by
  intro p u z
  have shift (l : List G) :
      After (glass (full h) c p u) l = glass (full h) c p (u * l.prod) :=
    congrArg (fun t => c ∘ t) (prefix_run h p u l)
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨[u⁻¹ * v],by rw [shift]; simp⟩
  · rintro ⟨l,rfl⟩
    exact ⟨u * l.prod,(shift l).symm⟩

theorem raw_menu : ExactMenu (full h) Replies := menu h id

def Resolves : Prop :=
  ∀ p r : Turn q, (∀ g : G, p (h g 0) = r (h g 0)) → p = r

def OddStep : Prop := ∃ k : G, sign (h k) = -1

theorem raw_distinct (res : Resolves h) {p r : Stone q} {u v : G}
    (e : full h p u = full h r v) : state h p u = state h r v := by
  apply res
  intro g
  simpa only [measured,List.prod_singleton] using
    (show full h p u [g] = full h r v [g] from congrFun e [g])

theorem lost (res : Resolves h) (odd : OddStep h) : Fail (full h) 1 := by
  obtain ⟨k,ok⟩ := odd
  intro p u f
  obtain ⟨r,e⟩ := (recurs_iff ..).mp f (k*u)
  have eq := raw_distinct h res e
  have es := congrArg sign (mul_right_cancel (show (r.val * h k) * h u = p.val * h u by
    rw [mul_assoc,←map_mul]; exact eq))
  rw [sign_mul,positive,ok,one_mul,positive] at es
  exact opposite_sign 1 es.symm

theorem found : Pass q (full h) 1 := by
  intro c p u
  apply (recurs_iff ..).mpr
  intro v
  let t : Turn q := state h p u * (h v)⁻¹
  have atV : t * h v = state h p u := by simp [t]
  obtain ⟨a,b,d,eq⟩ := collision c
  rcases Int.units_eq_one_or (sign t) with good|bad
  · let r : Stone q := ⟨t,(half_mem _ _).mpr good⟩
    have next : state h r v = state h p u := atV
    refine ⟨r,?_⟩
    funext l
    simp only [glass,Function.comp_apply,measured,next]
  · have even : sign (swap a b * t) = 1 := by rw [sign_mul,sign_swap d,bad]; decide
    let r : Stone q := ⟨_,(half_mem _ _).mpr even⟩
    have next : state h r v = swap a b * state h p u := by
      change (swap a b * t) * h v = _
      rw [mul_assoc,atV]
    refine ⟨r,?_⟩
    funext l
    simp only [glass,Function.comp_apply,measured,next]
    exact swap_same eq _

/-- All permutations are one concrete choice of adjustments. -/
theorem complete : Resolves (MonoidHom.id (Turn q)) := by
  intro p r e
  apply Equiv.Perm.ext
  intro i
  simpa using e (swap 0 i)

theorem complete_odd (hq : 0 < q) : OddStep (MonoidHom.id (Turn q)) := by
  obtain ⟨a,b,m,_⟩ := collision (q:=q) (fun _ => ⟨0,hq⟩)
  exact ⟨swap a b,sign_swap m⟩

theorem realisation (hq : 0 < q) :
    ∃ f : Stone q → Turn q → List (Turn q) → Fin (q+1),
    2 * Fintype.card (Stone q) = (q+1).factorial ∧
    ExactMenu f Replies ∧ Fail f 1 ∧ Pass q f 1 ∧
    Six (installation (Stone q) (1 : Turn q)) (Admit (plus f)) ∧
    (∀ i w, Elected (installation (Stone q) (1 : Turn q)) (Admit (plus f)) i w ↔ i = none) ∧
    ∀ c : Fin (q+1) → Fin q, ExactMenu (glass f c) Replies ∧
      Six (installation (Stone q) (1 : Turn q)) (Admit (plus (glass f c))) ∧
      ∀ i w, Elected (installation (Stone q) (1 : Turn q))
          (Admit (plus (glass f c))) i w ↔ i = none := by
  let k := MonoidHom.id (Turn q)
  exact ⟨full k,price hq,raw_menu k,lost k complete (complete_odd hq),found k,
    (conditions _ _).1,(conditions _ _).2,fun c => ⟨menu k c,conditions _ _⟩⟩

end Rotors
end Trays

#print axioms Trays.Rotors.positive
#print axioms Trays.Rotors.price
#print axioms Trays.Rotors.acts
#print axioms Trays.Rotors.measured
#print axioms Trays.Rotors.prefix_run
#print axioms Trays.Rotors.menu
#print axioms Trays.Rotors.raw_menu
#print axioms Trays.Rotors.raw_distinct
#print axioms Trays.Rotors.lost
#print axioms Trays.Rotors.found
#print axioms Trays.Rotors.complete
#print axioms Trays.Rotors.complete_odd
#print axioms Trays.Rotors.realisation
