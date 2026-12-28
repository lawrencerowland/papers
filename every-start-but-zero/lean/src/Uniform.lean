import Origin
import Mathlib.Topology.MetricSpace.PiNat
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

open TopologicalSpace Topology

/- A single compact system accommodates every positive shift.
   A point belongs if each of its prefixes occurs with bounded
   gaps in the original diary. -/

instance markFinite : Finite Mark := by
  let f : Fin 3 → Mark := fun i => if i.val = 0 then blank else if i.val = 1 then red else blue
  refine Finite.of_surjective f (fun c => ?_)
  cases c
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

instance markTopology : TopologicalSpace Mark := ⊥
instance discrete : DiscreteTopology Mark := ⟨rfl⟩

theorem forward {y : Row} (h : y ∈ language) (a : ℕ) : cut y a ∈ language := by
  intro k
  obtain ⟨w,f⟩ := h (a+k)
  refine ⟨w+a,fun t => ?_⟩
  obtain ⟨s,p,e,g⟩ := f t
  refine ⟨s+a,by omega,by omega,fun i d => ?_⟩
  rw [Nat.add_assoc,cut]
  exact g (a+i) (by omega)

theorem frequent_in {x y : Row} (p : x ∈ language) (q : y ∈ language) (k : ℕ) :
    ∃ t : ℕ, ∀ i < k, x (t+1+i) = y i := by
  obtain ⟨w,f⟩ := q k
  obtain ⟨_,z⟩ := p (w+k+1)
  obtain ⟨s,_,_,a⟩ := z 0
  obtain ⟨u,l,b,g⟩ := f (s+1)
  refine ⟨u-(s+1),fun i d => ?_⟩
  rw [← a _ (by omega : u-(s+1)+1+i < w+k+1),show s+(u-(s+1)+1+i) = u+i by omega,g i d]

theorem closed_language : IsClosed language := by
  apply isClosed_iff_nhds.mpr
  intro x h k
  obtain ⟨y,d,v⟩ := h (PiNat.cylinder x k)
    ((PiNat.isOpen_cylinder (fun _ => Mark) x k).mem_nhds (PiNat.self_mem_cylinder _ _))
  exact frequent_smaller (v k) le_rfl (fun j e => (d j e).symm)

abbrev Point := ↥language

instance compact : CompactSpace Point := isCompact_iff_compactSpace.mp closed_language.isCompact
instance metrizable : MetrizableSpace Point := by
  letI : MetrizableSpace Row := ⟨PiNat.metricSpace (E:=fun _ => Mark),rfl⟩
  infer_instance

def original : Point := ⟨diary,actual_live⟩

def step (x : Point) : Point := ⟨cut x.val 1,forward x.property 1⟩

theorem step_cont : Continuous step := by
  have g : Continuous (fun X : Row => cut X 1) :=
    continuous_pi fun j => continuous_apply (1+j)
  exact (g.comp continuous_subtype_val).subtype_mk _

theorem evaluation (x : Point) (t : ℕ) : (step^[t] x).val = cut x.val t := by
  induction t with
  | zero =>
    funext i
    rw [iterate_zero_apply,cut,Nat.zero_add]
  | succ t ih =>
    rw [iterate_succ_apply']
    change cut (step^[t] x).val 1 = _
    rw [ih,slice]

theorem around {U : Set Point} (p : IsOpen U) {x : Point} (h : x ∈ U) :
    ∃ k, ∀ y : Point, (∀ i < k, y.val i = x.val i) → y ∈ U := by
  obtain ⟨V,e,rfl⟩ := isOpen_induced_iff.mp p
  have l : x.val ∈ V := h
  obtain ⟨D,⟨z,k,rfl⟩,b,c⟩ := (PiNat.isTopologicalBasis_cylinders
    (fun _ => Mark)).mem_nhds_iff.mp (e.mem_nhds l)
  refine ⟨k,fun y a => c ?_⟩
  rw [←PiNat.mem_cylinder_iff_eq.mp b]
  exact fun i v => a i v

def Minimal {E : Type*} [TopologicalSpace E] (T : E → E) :=
  ∀ x U, IsOpen U → U.Nonempty → ∃ n : ℕ, T^[n+1] x ∈ U

theorem every_orbit : Minimal step := by
  rintro x U a ⟨y,h⟩
  obtain ⟨k,u⟩ := around a h
  obtain ⟨t,p⟩ := frequent_in x.property y.property k
  refine ⟨t,u _ ?_⟩
  rw [evaluation]
  exact p

end DayZero

#print axioms DayZero.forward
#print axioms DayZero.frequent_in
#print axioms DayZero.closed_language
#print axioms DayZero.step_cont
#print axioms DayZero.evaluation
#print axioms DayZero.around
#print axioms DayZero.every_orbit
