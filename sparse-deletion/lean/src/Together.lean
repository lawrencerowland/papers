import Continue
open Function Set TopologicalSpace
open scoped Classical
noncomputable section
namespace FiniteSums
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {T : X → X} {S : Y → Y} {U : Z → Z} {M N : Set X} {x : X} {y : Y}
variable {B A R : Set ℕ+} {D : Set ℕ}

theorem live_visits [CompactSpace X] [T2Space X] (a : lives T x) (c : Continuous T)
    {O : Set X} (o : IsOpen O) (d : x ∈ O) :
    Feedback.visits T x O ∈ Feedback.dcS := by
  apply Feedback.realisation
  intro E f g
  let V := O ∩ ⋂ i ∈ E, T^[i.val] ⁻¹' O
  have b : IsOpen V := by
    apply o.inter
    simpa only [Set.Finite.mem_toFinset] using
      isOpen_biInter_finset (s:=f.toFinset) (f:=fun i : ℕ+ => T^[i.val] ⁻¹' O)
        (fun i _ => o.preimage (c.iterate i.val))
  have v : x ∈ V := ⟨d,mem_iInter₂.mpr (fun _ t => g t)⟩
  refine Feedback.natural_conditions.ascent (frequent a c b v) (fun i e => ?_)
  change T^[i.val] x ∈ V at e
  refine ⟨e.1,fun j r => ?_⟩
  change T^[j.val+i.val] x ∈ O
  rw [iterate_add_apply]
  exact mem_iInter₂.mp e.2 j r

theorem pair_eval (T : X → X) (S : Y → Y) (x : X) (y : Y) (i : ℕ) :
    (pair T S)^[i] (x,y) = (T^[i] x,S^[i] y) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [iterate_succ_apply',ih,pair]

theorem dcS_up : Feedback.up Feedback.dcS := by
  rw [Feedback.characterize]
  exact Feedback.generated_up _

theorem both [CompactSpace Y] [T2Space Y] (u : accompanies S)
    (s : Continuous S) {O : Set Y} (o : IsOpen O) (t : y ∈ O)
    (b : B ∈ Feedback.dcS) : B ∩ Feedback.visits S y O ∈ Feedback.dcS := by
  obtain ⟨X,top,comp,met,T,c,a,x,V,v,w,e⟩ := b
  have l := u X T x (Feedback_min a x) y
  have j : (x,y) ∈ V ×ˢ O := ⟨w,t⟩
  apply dcS_up (live_visits l (c.prod_map s) (v.prod o) j)
  intro i q
  change (pair T S)^[i.val] (x,y) ∈ V ×ˢ O at q
  rw [pair_eval] at q
  exact ⟨e q.1,q.2⟩

def posPart (D : Set ℕ) := {n : ℕ+ | n.val ∈ D}
def natural (A : Set ℕ+) := (fun i : ℕ+ => i.val) '' A

def accompanied (D : Set ℕ) :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
    (S : Y → Y), accompanies S ∧ Continuous S ∧ ∃ y O, IsOpen O ∧ y ∈ O ∧
      Feedback.visits S y O ⊆ posPart D

theorem retains (a : A ∈ Feedback.dcPS) (d : accompanied D) :
    A ∩ posPart D ∈ Feedback.dcPS := by
  obtain ⟨B,b,R,r,e⟩ := a
  obtain ⟨Y,top,comp,sep,S,u,s,y,O,o,t,w⟩ := d
  have v : B ∩ posPart D ∈ Feedback.dcS :=
    dcS_up (both u s o t b) (fun _ j => ⟨j.1,w j.2⟩)
  exact ⟨_,v,R,r,by rw [e,inter_right_comm]⟩

end FiniteSums

#print axioms FiniteSums.live_visits
#print axioms FiniteSums.pair_eval
#print axioms FiniteSums.dcS_up
#print axioms FiniteSums.both
#print axioms FiniteSums.retains
