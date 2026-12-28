import Delays
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/- The compact metrizable system used to refute a countable
   representation. Positive time j+1 reads coordinate j+1
   of the chosen point, an offset accounted for below. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology

def language := {X : Word | admits X}

theorem closed_language : IsClosed language := by
  apply isClosed_iff_nhds.mpr
  intro x h k
  obtain ⟨y,d,v⟩ := h (PiNat.cylinder x k)
    ((PiNat.isOpen_cylinder (fun _ => Bool) x k).mem_nhds (PiNat.self_mem_cylinder _ _))
  obtain ⟨t,p⟩ := v k
  refine ⟨t,fun j l => ?_⟩
  simpa only [Nat.zero_add,d j l] using p j l

abbrev Point := ↥language

instance compact : CompactSpace Point := isCompact_iff_compactSpace.mp closed_language.isCompact

instance metrizable : MetrizableSpace Point := by
  letI : MetrizableSpace Word := ⟨PiNat.metricSpace (E:=fun _ => Bool),rfl⟩
  infer_instance

instance inhabited : Nonempty Point := ⟨⟨limitWord,limit_ok⟩⟩

theorem complete_baire (E : Type) [MetricSpace E] [CompactSpace E] : BaireSpace E := by
  infer_instance

instance category : BaireSpace Point := by
  letI : MetricSpace Point := metrizableSpaceMetric Point
  exact complete_baire Point

def step (x : Point) : Point := ⟨read x.val 1,advance x.property 1⟩

theorem continuous_read (t : ℕ) : Continuous (fun X => read X t) :=
  continuous_pi fun j => continuous_apply (t+j)

theorem step_cont : Continuous step :=
  ((continuous_read 1).comp continuous_subtype_val).subtype_mk _

theorem evaluation (x : Point) (t : ℕ) : (step^[t] x).val = read x.val t := by
  induction t with
  | zero => exact (time_zero x.val).symm
  | succ t ih =>
    rw [iterate_succ_apply']
    change read (step^[t] x).val 1 = _
    rw [ih,read_twice]

theorem neighbourhood {U : Set Point} (p : IsOpen U) {x : Point} (h : x ∈ U) :
    ∃ k, ∀ y : Point, copy y.val 0 x.val 0 k → y ∈ U := by
  obtain ⟨V,e,rfl⟩ := isOpen_induced_iff.mp p
  have l : x.val ∈ V := h
  obtain ⟨D,⟨z,k,rfl⟩,b,c⟩ := (PiNat.isTopologicalBasis_cylinders
    (fun _ => Bool)).mem_nhds_iff.mp (e.mem_nhds l)
  refine ⟨k,fun y a => c ?_⟩
  rw [←PiNat.mem_cylinder_iff_eq.mp b]
  exact fun i v => by simpa only [Nat.zero_add] using a i v

def Minimal {E : Type*} [TopologicalSpace E] (T : E → E) :=
  ∀ x U, IsOpen U → U.Nonempty → ∃ n : ℕ, T^[n+1] x ∈ U

theorem every_orbit : Minimal step := by
  rintro x U a ⟨y,h⟩
  obtain ⟨k,u⟩ := neighbourhood a h
  obtain ⟨_,w⟩ := returns x.property y.property k
  obtain ⟨t,l,_,g⟩ := w 1
  refine ⟨t-1,u _ ?_⟩
  rw [evaluation,Nat.sub_add_cancel l]
  intro j d
  simpa only [read,Nat.zero_add] using g j d

end ThickTimes

/- Every positive hitting-time set in a compact minimal system
   has bounded gaps and repeats every finite pattern of hits
   with bounded gaps. We only require the positive entries in
   a pattern of hits to repeat. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
variable {E : Type*} [TopologicalSpace E] {T : E → E} {x : E} {U : Set E}

def visits (T : E → E) (x : E) (U : Set E) := {i : ℕ | T^[i+1] x ∈ U}

theorem gaps [CompactSpace E] (a : Minimal T) (c : Continuous T)
    (x : E) (p : IsOpen U) (v : U.Nonempty) : Syndetic (visits T x U) := by
  let Z := fun i : ℕ => T^[i+1] ⁻¹' U
  have o : ∀ i, IsOpen (Z i) := fun i => p.preimage (c.iterate (i+1))
  have l : univ ⊆ ⋃ i, Z i := fun y _ => mem_iUnion.mpr (a y U p v)
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover Z o l
  refine ⟨s.sup id+1,fun n => ?_⟩
  obtain ⟨i,b,d⟩ := mem_iUnion₂.mp (h (mem_univ (T^[n] x)))
  have e : i ≤ s.sup id := Finset.le_sup (f:=id) b
  refine ⟨n+i,by omega,by omega,?_⟩
  change T^[n+i+1] x ∈ U
  rw [show n+i+1=i+1+n by omega,iterate_add_apply]
  exact d

theorem visits_repeat [CompactSpace E] (a : Minimal T) (c : Continuous T)
    (x : E) (p : IsOpen U) (v : U.Nonempty) : Repeats (visits T x U) := by
  classical
  refine ⟨gaps a c x p v,fun k => ?_⟩
  let f := (Finset.range k).filter (fun i => i ∈ visits T x U)
  let V := ⋂ i ∈ f, T^[i+1] ⁻¹' U
  have o : IsOpen V := isOpen_biInter_finset (fun i _ => p.preimage (c.iterate (i+1)))
  have v0 : x ∈ V := mem_iInter₂.mpr (fun _ d => (Finset.mem_filter.mp d).2)
  obtain ⟨h,l⟩ := gaps a c x o ⟨x,v0⟩
  refine ⟨h+1,fun n => ?_⟩
  obtain ⟨u,b,d,e⟩ := l n
  refine ⟨u+1,by omega,by omega,fun j g y => ?_⟩
  have r : j ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr g,y⟩
  change T^[u+1] x ∈ V at e
  change T^[u+1+j+1] x ∈ U
  rw [show u+1+j+1=j+1+(u+1) by omega,iterate_add_apply]
  exact mem_iInter₂.mp e j r

def DynamicallyThick (A : Set ℕ) :=
  ∀ (E : Type) [TopologicalSpace E] [CompactSpace E] [MetrizableSpace E]
    (T : E → E), Continuous T → Minimal T →
    ∀ x U, IsOpen U → U.Nonempty → (A ∩ visits T x U).Nonempty

def DynamicallySyndetic (S : Set ℕ) :=
  ∃ (E : Type) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : MetrizableSpace E)
    (T : E → E), Continuous T ∧ Minimal T ∧
    ∃ x U, IsOpen U ∧ U.Nonempty ∧ visits T x U ⊆ S

theorem thick_parts (h : ∀ k, ∃ n ≥ k, n ∈ J) : DynamicallyThick (part J) := by
  intro E top comp _metr T c a x U p v
  obtain ⟨t,l,w⟩ := repeats_hit (visits_repeat a c x p v) h
  exact ⟨t,w,l⟩

theorem thick_target : DynamicallyThick target := by
  intro E top comp _metr T c a x U p v
  obtain ⟨t,l,w,_⟩ := repeats_hit (J:=univ) (visits_repeat a c x p v)
    (fun n => ⟨n,le_rfl,mem_univ _⟩)
  exact ⟨t,w,l⟩

end ThickTimes

/- Any point gives a genuine set of positive visiting times.
   The predecessor is important here, since coordinate zero
   denotes time one. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology

def support (X : Word) := {i | X i = true}

def one := {x : Point | x.val 0 = true}

theorem onto : Surjective step := by
  intro y
  by_contra p
  have h := (isCompact_range step_cont).isClosed
  obtain ⟨n,g⟩ := every_orbit y _ h.isOpen_compl ⟨y,p⟩
  rw [iterate_succ_apply'] at g
  exact g (mem_range_self _)

theorem one_open : IsOpen one := by
  have c : Continuous (fun x : Point => x.val 0) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (isOpen_discrete {true}).preimage c

theorem one_exists : one.Nonempty := by
  obtain ⟨t,_,_,v⟩ := aligned limit_ok 0 0 true
  refine ⟨⟨read limitWord t,advance limit_ok t⟩,?_⟩
  change read limitWord t 0 = true
  simpa only [read,Nat.zero_add,flip,if_true,block,Bool.not_false] using v 0 (pos 0)

theorem supports (p : admits X) : DynamicallySyndetic (support X) := by
  obtain ⟨x,h⟩ := onto ⟨X,p⟩
  refine ⟨Point,inferInstance,inferInstance,inferInstance,step,step_cont,every_orbit,x,one,
    one_open,one_exists,fun j q => ?_⟩
  change (step^[j+1] x).val 0 = true at q
  rw [iterate_succ_apply,h,evaluation] at q
  simpa only [support,mem_setOf_eq,read,Nat.add_zero] using q

def gap (B : Set ℕ) (k : ℕ) := {x : Point | ∃ t, ∀ j < k, t+j ∈ B → x.val (t+j) = false}

theorem gap_open (B : Set ℕ) (k : ℕ) : IsOpen (gap B k) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨t,a⟩
  have h := ((PiNat.isOpen_cylinder (fun _ => Bool) x.val (t+k)).preimage
    (continuous_subtype_val (p:=fun x : Word => x ∈ language))).mem_nhds
    (show x.val ∈ PiNat.cylinder x.val (t+k) from PiNat.self_mem_cylinder _ _)
  refine Filter.mem_of_superset h (fun y d => ⟨t,fun i l w => ?_⟩)
  exact (d (t+i) (by omega)).trans (a _ l w)

theorem gap_dense (a : Thick H) (p : B ∩ H ⊆ target) (k : ℕ) : Dense (gap B k) := by
  rw [dense_iff_inter_open]
  rintro U u ⟨x,e⟩
  obtain ⟨m,b⟩ := neighbourhood u e
  obtain ⟨t,Y,y,l,h,v⟩ := extend x.property a m k
  exact ⟨⟨Y,y⟩,b _ l,t,fun j q r => (h _ q).trans (p ⟨r,v j q⟩)⟩

theorem fails (x : Point) (h : ∀ k, x ∈ gap B k) :
    ¬ Syndetic (support x.val ∩ B) := by
  rintro ⟨k,y⟩
  obtain ⟨t,p⟩ := h k
  obtain ⟨u,l,e,a,b⟩ := y t
  have c := p (u-t) (by omega) (by rwa [Nat.add_sub_of_le l])
  rw [Nat.add_sub_of_le l,show x.val u = true from a] at c
  contradiction

end ThickTimes

#print axioms ThickTimes.closed_language
#print axioms ThickTimes.complete_baire
#print axioms ThickTimes.continuous_read
#print axioms ThickTimes.step_cont
#print axioms ThickTimes.evaluation
#print axioms ThickTimes.neighbourhood
#print axioms ThickTimes.every_orbit
#print axioms ThickTimes.gaps
#print axioms ThickTimes.visits_repeat
#print axioms ThickTimes.thick_parts
#print axioms ThickTimes.thick_target
#print axioms ThickTimes.onto
#print axioms ThickTimes.one_open
#print axioms ThickTimes.one_exists
#print axioms ThickTimes.supports
#print axioms ThickTimes.gap_open
#print axioms ThickTimes.gap_dense
#print axioms ThickTimes.fails
