import ReturnFibre
/-! Adding the record of target membership to a starting point. The orbit map need not be continuous as a function of the initial point. -/
namespace Chorus
noncomputable section
open Set Blue Joint Function Classical Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} {K U V : Set X}

def track (T : X → X) (U : Set X) (x : X) : X × Word :=
  (x,fun n => decide (T^[n] x ∈ U))

def follow (T : X → X) (z : X × Word) : X × Word :=
  (T z.1,fun n => z.2 (n+1))

def litStart (X : Type*) : Set (X × Word) := {w | w.2 0 = true}

theorem litOpen (X : Type*) [TopologicalSpace X] : IsClopen (litStart X) := by
  have c : Continuous (fun w : X × Word => w.2 0) := (continuous_apply 0).comp continuous_snd
  exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage c,
    (isOpen_discrete ({true} : Set Bool)).preimage c⟩

theorem continuous_follow (c : Continuous T) : Continuous (follow T) :=
  (c.comp continuous_fst).prod_mk (continuous_pi fun n =>
    (continuous_apply (n+1)).comp continuous_snd)

theorem watch (T : X → X) (U : Set X) (x : X) (n : ℕ) :
    (follow T)^[n] (track T U x) = track T U (T^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [follow,track,iterate_succ_apply]

theorem record (T : X → X) (U : Set X) (x : X) :
    Diary (follow T) (track T U x) (litStart X) = Diary T x U := by
  ext n
  simp only [Diary,mem_setOf,watch]
  simp only [litStart,mem_setOf,track,iterate_zero_apply,decide_eq_true_eq]

def limits (T : X → X) (x : X) :=
  closure {v : X | ∃ n : ℕ, 0 < n ∧ T^[n] x = v}

theorem fibres_inside {Y : Type} [TopologicalSpace Y] (x : X) (S : Y → Y) (y : Y) :
    fibre T x S y ⊆ limits T x := by
  refine contained isClosed_closure (S:=S) ⟨univ,isOpen_univ,mem_univ _⟩ ?_
  exact fun n p _ => subset_closure ⟨n,p,rfl⟩

theorem with_limits [CompactSpace X] (c : Continuous T) (o : IsClopen U) :
    Diary T x U ∈ central ↔ found T x (U ∩ limits T x) := by
  constructor
  · rintro ⟨Y,t,b,_,S,r,g,y,W,v,a,e⟩
    exact ⟨_,subset_inter (contained o.1 ⟨W,v,a⟩ (fun n p h => (e n p h).2))
      (fibres_inside x S y),solid c r g x y⟩
  · rintro ⟨K,a,h⟩
    exact enough c o.2 ⟨K,fun _ v => (a v).1,h⟩

theorem question_6_2 [CompactSpace X] (c : Continuous T) (x : X) (U : Set X) :
    Diary T x U ∈ central ↔ found (follow T) (track T U x)
      (litStart X ∩ limits (follow T) (track T U x)) := by
  rw [←with_limits (continuous_follow c) (litOpen X),record]

end
end Chorus

#print axioms Chorus.litOpen
#print axioms Chorus.continuous_follow
#print axioms Chorus.watch
#print axioms Chorus.record
#print axioms Chorus.fibres_inside
#print axioms Chorus.with_limits
#print axioms Chorus.question_6_2
