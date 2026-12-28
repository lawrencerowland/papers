import LimitsOfBlocks
import Mathlib.Topology.MetricSpace.PiNat
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
open TopologicalSpace Topology
variable {y : Tape}

theorem closed_language : IsClosed (language y) := by
  apply isClosed_iff_nhds.mpr
  intro x h k
  obtain ⟨y,d,v⟩ := h (PiNat.cylinder x k)
    ((PiNat.isOpen_cylinder (fun _ => Bool) x k).mem_nhds (PiNat.self_mem_cylinder _ _))
  obtain ⟨w,f⟩ := v k
  refine ⟨w,fun t => ?_⟩
  obtain ⟨s,a,b,e⟩ := f t
  exact ⟨s,a,b,fun i l => (e i l).trans (d i l)⟩

abbrev Point (y : Tape) := ↥(language y)

instance compact : CompactSpace (Point y) := isCompact_iff_compactSpace.mp closed_language.isCompact
instance metrizable : MetrizableSpace (Point y) := by
  letI : MetrizableSpace Tape := ⟨PiNat.metricSpace (E:=fun _ => Bool),rfl⟩
  infer_instance

def step (x : (Point y)) : (Point y) := ⟨cut x.val 1,forward x.property 1⟩

theorem step_cont : Continuous (@step y) := by
  have g : Continuous (fun X : Tape => cut X 1) :=
    continuous_pi fun j => continuous_apply (1+j)
  exact (g.comp continuous_subtype_val).subtype_mk _

theorem evaluation (x : (Point y)) (t : ℕ) : (step^[t] x).val = cut x.val t := by
  induction t with
  | zero =>
    funext i
    rw [iterate_zero_apply,cut,Nat.zero_add]
  | succ t ih =>
    rw [iterate_succ_apply']
    change cut (step^[t] x).val 1 = _
    rw [ih,slice]

theorem around {U : Set (Point y)} (p : IsOpen U) {x : (Point y)} (h : x ∈ U) :
    ∃ k, ∀ y : (Point y), (∀ i < k, y.val i = x.val i) → y ∈ U := by
  obtain ⟨V,e,rfl⟩ := isOpen_induced_iff.mp p
  have l : x.val ∈ V := h
  obtain ⟨D,⟨z,k,rfl⟩,b,c⟩ := (PiNat.isTopologicalBasis_cylinders
    (fun _ => Bool)).mem_nhds_iff.mp (e.mem_nhds l)
  refine ⟨k,fun y a => c ?_⟩
  rw [←PiNat.mem_cylinder_iff_eq.mp b]
  exact fun i v => a i v

def Minimal {X : Type*} [TopologicalSpace X] (T : X → X) :=
  ∀ x, Dense (range (fun n : ℕ+ => T^[n.val] x))

theorem every_orbit : Minimal (@step y) := by
  intro x
  rw [dense_iff_inter_open]
  rintro U a ⟨z,h⟩
  obtain ⟨k,u⟩ := around a h
  obtain ⟨t,p⟩ := frequent_in x.property z.property k
  refine ⟨step^[t.val] x,u _ ?_,t,rfl⟩
  rw [evaluation]
  exact p

def lit (y : Tape) := {x : Point y | x.val 0 = true}

theorem lit_open : IsOpen (lit y) := by
  have c : Continuous (fun x : Point y => x.val 0) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (isOpen_discrete {true}).preimage c

end Feedback

#print axioms Feedback.closed_language
#print axioms Feedback.step_cont
#print axioms Feedback.evaluation
#print axioms Feedback.around
#print axioms Feedback.every_orbit
#print axioms Feedback.lit_open
