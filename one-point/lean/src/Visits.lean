import Calendar
import Timetables
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
Bridge to the direct dynamical definitions in positive time.
Some elementary compact-cover and cylinder arguments are adapted from
the earlier ThickTimes development in lawrencerowland/papers.
-/
namespace Blue
open Set Function TopologicalSpace Topology

def Minimal {X : Type*} [TopologicalSpace X] (T : X → X) :=
  ∀ x U, IsOpen U → U.Nonempty → ∃ i : ℕ, 0 < i ∧ T^[i] x ∈ U

/-- Positive times only. Containment of a visit set is enough. -/
def central : Tests :=
  {S | ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (T : X → X) (_ : Continuous T) (_ : Minimal T) (x : X) (U : Set X),
    IsOpen U ∧ x ∈ U ∧ ∀ i : ℕ, 0 < i → T^[i] x ∈ U → i ∈ S}

def Pointwise (A : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (T : X → X), Continuous T → Minimal T → ∀ (x : X) (U : Set X),
    IsOpen U → x ∈ U → ∃ i ∈ A, 0 < i ∧ T^[i] x ∈ U

theorem direct {A : Set ℕ} : Pointwise A ↔ Hits A central := by
  constructor
  · rintro p S ⟨X,t,c,m,T,f,h,x,U,o,v,w⟩
    obtain ⟨i,u,l,g⟩ := @p X t c m T f h x U o v
    exact ⟨i,u,w i l g⟩
  · intro h X t c m T f a x U o u
    exact h {i : ℕ | 0 < i ∧ T^[i] x ∈ U} ⟨X,t,c,m,T,f,a,x,U,o,u,fun _ e r => ⟨e,r⟩⟩

section
variable {E : Type*} [TopologicalSpace E] [CompactSpace E] {T : E → E} {x : E} {U : Set E}

theorem bounded (a : Minimal T) (c : Continuous T) (x : E) (o : IsOpen U) (v : U.Nonempty) :
    Often (fun t => 0 < t ∧ T^[t] x ∈ U) := by
  let V := fun t : ℕ => T^[t+1] ⁻¹' U
  have p : ∀ i, IsOpen (V i) := fun i => o.preimage (c.iterate (i+1))
  have l : univ ⊆ ⋃ i, V i := by
    intro y _
    obtain ⟨i,h,f⟩ := a y U o v
    refine mem_iUnion.mpr ⟨i-1,?_⟩
    change T^[i-1+1] y ∈ U
    rwa [Nat.sub_add_cancel h]
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover V p l
  refine ⟨s.sup id+1,fun n => ?_⟩
  obtain ⟨i,b,d⟩ := mem_iUnion₂.mp (h (mem_univ (T^[n] x)))
  have e : i ≤ s.sup id := Finset.le_sup (f:=id) b
  exact ⟨i+1+n,by omega,by omega,by omega, by rw [iterate_add_apply]; exact d⟩

/-- Choose one return in each residue class that occurs. Any common
return of that finite list permutes the available residues. The proof
iterates addition until the residue is zero, avoiding any invertibility
assumption on T. -/
theorem in_power (a : Minimal T) (c : Continuous T) (o : IsOpen U) (v : x ∈ U)
    (d : ℕ) (hd : 0 < d) :
    Often (fun t => 0 < t ∧ d ∣ t ∧ T^[t] x ∈ U) := by
  classical
  let P (r : ℕ) := ∃ i : ℕ, T^[i] x ∈ U ∧ i % d = r
  let A := (Finset.range d).filter P
  have choose_r : ∀ r, ∃ i : ℕ, r ∈ A → T^[i] x ∈ U ∧ i % d = r := by
    intro r
    by_cases h : r ∈ A
    · obtain ⟨i,b⟩ := (Finset.mem_filter.mp h).2
      exact ⟨i,fun _ => b⟩
    · exact ⟨0,fun s => (h s).elim⟩
  choose f p using choose_r
  let V := ⋂ r ∈ A, T^[f r] ⁻¹' U
  have q : IsOpen V := isOpen_biInter_finset (fun i _ => o.preimage (c.iterate (f i)))
  have y : x ∈ V := mem_iInter₂.mpr (fun i s => (p i s).1)
  obtain ⟨g,w⟩ := bounded a c x q ⟨x,y⟩
  refine ⟨g + A.sup f,fun n => ?_⟩
  obtain ⟨t,l,h,u,z⟩ := w n
  have step {r : ℕ} (b : r ∈ A) : T^[f r + t] x ∈ U := by
    rw [iterate_add_apply]
    exact mem_iInter₂.mp z r b
  have modval {j : ℕ} (b : j*t % d ∈ A) :
      (f (j*t % d) + t) % d = ((j+1)*t) % d := by
    rw [Nat.succ_mul,Nat.add_mod,Nat.add_mod (j*t) t,(p _ b).2]
  have closed : ∀ j : ℕ, j*t % d ∈ A := by
    intro j
    induction j with
    | zero =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),0,v,by simp⟩
    | succ j ih =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),_,step ih,modval ih⟩
  have b := closed (d-1)
  have bound := Finset.le_sup (f:=f) b
  refine ⟨f ((d-1)*t%d)+t,by omega,by omega,by omega,?_,step b⟩
  rw [Nat.dvd_iff_mod_eq_zero,modval b,Nat.sub_add_cancel hd,Nat.mul_mod_right]

theorem satisfies (a : Minimal T) (c : Continuous T) (o : IsOpen U) (v : x ∈ U) :
    Returns (fun i => T^[i] x ∈ U) := by
  refine ⟨v,(bounded a c x o ⟨x,v⟩).weaken (fun _ h => h.2),?_,?_⟩
  · intro d hd
    obtain ⟨t,_,h⟩ := (in_power a c o v d hd).late 0
    exact ⟨t,h⟩
  · intro d hd m n r s
    have p := o.inter ((o.preimage (c.iterate m)).inter (o.preimage (c.iterate n)))
    apply (in_power a c p (show x ∈ U ∩ (T^[m] ⁻¹' U ∩ T^[n] ⁻¹' U) from ⟨v,r,s⟩) d hd).weaken
    rintro t ⟨l,b,g,e,u⟩
    exact ⟨l,b,g,by rw [Nat.add_comm,iterate_add_apply]; exact e,
      by rw [Nat.add_comm,iterate_add_apply]; exact u⟩

end

theorem recurrence {D : Scale} {Z : PairSeq} (g : Guards Z) : Pointwise (D.blue Z) := by
  intro X _ _ _ T c a x U o v
  obtain ⟨t,u,w⟩ := D.must_hit g (satisfies a c o v)
  exact ⟨t,u,u.1,w⟩

namespace Orbit
variable {w : Word}

/-- The one-sided subshift defined by the finite factors of w. -/
def sub (w : Word) := {y : Word | ∀ n, ∃ t, ∀ i < n, y i = w (t+i)}

theorem closed (w : Word) : IsClosed (sub w) := by
  apply isClosed_iff_nhds.mpr
  intro x h k
  obtain ⟨y,d,v⟩ := h (PiNat.cylinder x k)
    ((PiNat.isOpen_cylinder (fun _ => Bool) x k).mem_nhds (PiNat.self_mem_cylinder _ _))
  obtain ⟨t,p⟩ := v k
  exact ⟨t,fun i l => (d i l).symm.trans (p i l)⟩

abbrev Phase (w : Word) := ↥(sub w)

instance compact (w : Word) : CompactSpace (Phase w) :=
  isCompact_iff_compactSpace.mp (closed w).isCompact

instance metrizable (w : Word) : MetrizableSpace (Phase w) := by
  letI : MetrizableSpace Word := ⟨PiNat.metricSpace (E:=fun _ => Bool),rfl⟩
  infer_instance

def start (w : Word) : Phase w := ⟨w,fun n => ⟨0,by simp⟩⟩

def step (x : Phase w) : Phase w := by
  refine ⟨fun i => x.val (i+1),fun k => ?_⟩
  obtain ⟨t,p⟩ := x.property (k+1)
  exact ⟨t+1,fun i l => by dsimp only; rw [p (i+1) (by omega),show t+(i+1) = t+1+i by omega]⟩

theorem cont (w : Word) : Continuous (@step w) := by
  have a : Continuous (fun y : Word => fun i : ℕ => y (i+1)) :=
    continuous_pi fun i => continuous_apply (i+1)
  exact (a.comp continuous_subtype_val).subtype_mk _

theorem evaluate (x : Phase w) (t i : ℕ) : (step^[t] x).val i = x.val (t+i) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply']
    change (step^[t] x).val (i+1) = _
    rw [ih,show t+(i+1) = t+1+i by omega]

theorem neighbourhood {U : Set (Phase w)} (p : IsOpen U) {x : Phase w} (h : x ∈ U) :
    ∃ k, ∀ y : Phase w, (∀ i < k, y.val i = x.val i) → y ∈ U := by
  obtain ⟨V,e,rfl⟩ := isOpen_induced_iff.mp p
  have l : x.val ∈ V := h
  obtain ⟨D,⟨z,k,rfl⟩,b,c⟩ := (PiNat.isTopologicalBasis_cylinders
    (fun _ => Bool)).mem_nhds_iff.mp (e.mem_nhds l)
  refine ⟨k,fun y a => c ?_⟩
  rw [←PiNat.mem_cylinder_iff_eq.mp b]
  exact a

theorem minimal (h : Uniform w) : Minimal (@step w) := by
  rintro x U p ⟨y,s⟩
  obtain ⟨k,g⟩ := neighbourhood p s
  obtain ⟨m,b⟩ := y.property k
  obtain ⟨d,r⟩ := h (m+k)
  obtain ⟨n,l⟩ := x.property (1+d+m+k)
  obtain ⟨t,a,c,q⟩ := r (n+1)
  refine ⟨t-n+m,by omega,g _ ?_⟩
  intro i e
  rw [evaluate,l _ (by omega),show n+(t-n+m+i) = t+(m+i) by omega,q _ (by omega),b i e]

theorem positive (h : Uniform w) (z : w 0 = true) :
    {t | 0 < t ∧ w t = true} ∈ central := by
  let U : Set (Phase w) := {x | x.val 0 = true}
  have c : Continuous (fun z : Word => z 0) := continuous_apply 0
  have f : Continuous (fun x : Phase w => x.val 0) := c.comp continuous_subtype_val
  have p : IsOpen U := (isOpen_discrete ({true} : Set Bool)).preimage f
  refine ⟨Phase w,inferInstance,inferInstance,inferInstance,step,cont w,minimal h,start w,
    U,p,z,fun i l b => ⟨l,?_⟩⟩
  change (step^[i] (start w)).val 0 = true at b
  rwa [evaluate,Nat.add_zero] at b

end Orbit
end Blue

#print axioms Blue.direct
#print axioms Blue.bounded
#print axioms Blue.in_power
#print axioms Blue.satisfies
#print axioms Blue.recurrence
#print axioms Blue.Orbit.closed
#print axioms Blue.Orbit.cont
#print axioms Blue.Orbit.evaluate
#print axioms Blue.Orbit.neighbourhood
#print axioms Blue.Orbit.minimal
#print axioms Blue.Orbit.positive
