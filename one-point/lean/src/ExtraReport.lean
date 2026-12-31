import MetricProximity
import ChangingSpace
/-! Close the graph of an extra binary observation along orbits that avoid one discontinuity. Above an avoiding orbit the lift is unique. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {X : Type} [TopologicalSpace X] {T : X → X} {a x y : X} {f : X → Bool} {K : Set X}
variable {n : ℕ}

def avoids (T : X → X) (a : X) := {x | ∀ n : ℕ, T^[n] x ≠ a}
def extra (T : X → X) (f : X → Bool) (x : X) := (x,fun n : ℕ => f (T^[n] x))
def closedRecord (T : X → X) (f : X → Bool) (a : X) :=
  closure (extra T f '' avoids T a)

theorem avoids_next (b : x ∈ avoids T a) : T x ∈ avoids T a :=
  fun n => b (n+1)

theorem next_extra (c : Continuous T) (f : X → Bool) (a : X) :
    MapsTo (follow T) (closedRecord T f a) (closedRecord T f a) := by
  apply MapsTo.closure _ (continuous_follow c)
  rintro _ ⟨y,v,rfl⟩
  exact ⟨T y,avoids_next v,rfl⟩

abbrev Extension (T : X → X) (f : X → Bool) (a : X) := ↥(closedRecord T f a)
def go (c : Continuous T) (f : X → Bool) (a : X) := restrict (next_extra c f a)
def forgetBit (w : Extension T f a) := w.val.1
def extraBits (w : Extension T f a) := w.val.2

theorem forgetBit_cont : Continuous (forgetBit (T:=T) (f:=f) (a:=a)) := continuous_subtype_val.fst
theorem extraBits_cont : Continuous (extraBits (T:=T) (f:=f) (a:=a)) := continuous_subtype_val.snd
theorem go_cont (c : Continuous T) (f : X → Bool) (a : X) : Continuous (go c f a) :=
  restrict_cont _ (continuous_follow c)
theorem forgetBit_comm (c : Continuous T) (f : X → Bool) (a : X) :
    Semiconj forgetBit (go c f a) T := fun _ => rfl

def quietOff (f : X → Bool) (a : X) := ∀ x, x ≠ a → ContinuousAt f x

theorem readable_at (c : Continuous T) (l : quietOff f a) (w : Extension T f a)
    (v : T^[n] (forgetBit w) ≠ a) : extraBits w n = f (T^[n] (forgetBit w)) := by
  have p : ContinuousAt (fun y : X × Word => f (T^[n] y.1)) w.val :=
    (l _ v).comp (x:=w.val) ((c.iterate n).comp continuous_fst).continuousAt
  have r : ∀ᶠ y : X × Word in 𝓝 w.val, f (T^[n] y.1) = f (T^[n] (forgetBit w)) :=
    p ((isOpen_discrete _).mem_nhds (mem_singleton _))
  have t : ∀ᶠ y : X × Word in 𝓝 w.val, y.2 n = extraBits w n :=
    ((continuous_apply n).comp continuous_snd).continuousAt
      ((isOpen_discrete _).mem_nhds (mem_singleton _))
  obtain ⟨_,⟨y,_,rfl⟩,d,e⟩ := frequently_iff_forall_eventually_exists_and.mp
    (mem_closure_iff_frequently.mp w.property) (r.and t)
  exact e.symm.trans d

theorem single_above (c : Continuous T) (l : quietOff f a) {w z : Extension T f a}
    (v : forgetBit w ∈ avoids T a) (b : forgetBit w = forgetBit z) : w = z := by
  have d : forgetBit z ∈ avoids T a := b ▸ v
  exact Subtype.ext (Prod.ext b (funext fun n =>
    (readable_at c l w (v n)).trans ((congrArg (fun x => f (T^[n] x)) b).trans
      (readable_at c l z (d n)).symm)))
end
end Lens

#print axioms Lens.avoids_next
#print axioms Lens.next_extra
#print axioms Lens.forgetBit_cont
#print axioms Lens.extraBits_cont
#print axioms Lens.go_cont
#print axioms Lens.forgetBit_comm
#print axioms Lens.readable_at
#print axioms Lens.single_above
