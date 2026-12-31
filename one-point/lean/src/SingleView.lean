import AlbumBank
import OneSchedule
/-! Each finite view of the colours of a proper carrier admits a branch that passes the same checks on the same dates. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set State} {W : Dates} {D : Set Hue}

theorem branch_shift (v : pick s vault) (q : describes s H) (A B : Bank) (z : Hue) (n r : ℕ) :
    shiftSeen A (lit B s z) (take n (z-H r)) := by
  intro m
  obtain ⟨l,u⟩ := correct_row q r n
  obtain ⟨k,d,b,e,_,_⟩ := later vault r 0 0 (l+m)
  refine ⟨p k*3,fun t a => ?_⟩
  have w := a.trans_le ((Nat.le_add_left _ _).trans d) |>.trans (grows _)
  refine ⟨by have := pos k;omega,?_⟩
  rw [signal _ w,signal _ w,vault_signal v b,request_dark,plain]
  simp only [turn,map_add,map_sub,u _ (by omega) e]

def passes (A : Bank) (W : Dates) (s : Word) (z f : Hue) :=
  ∀ t ∈ W, compatible (n:=0) (fun _ => univ) (lit A s z) f ∅ t

def readable (A : Bank) (W : Dates) (D : Shade) :=
  ∀ n, ∃ R : ℕ → Set (Chips n), supported A R W ∧ R 0 = take n '' D

theorem recorded (w : works A K) : readable A (commonTimes A K) (display '' K) :=
  fun n => ⟨_,schedule w n,initial_set _ _ _⟩

theorem lamp_only (w : readable A W D) :
    supported A (n:=0) (fun _ => univ) W := by
  obtain ⟨_,d,_⟩ := w 0
  refine ⟨d.1,fun a l b => ?_,fun t e p => ⟨(d.2.2 _ e p).1,mem_univ _⟩⟩
  exact (d.2.1 a l b).weaken fun j h => ⟨h.1,fun i q e => ⟨(h.2 i q e).1,Subset.rfl⟩⟩

def meets (C : ClosedInput) (o : Baire) (s : Word) (H : Album) :=
  pick s vault ∧ Clique (Nodes.graph C o) (laterOn s vault) ∧
    ∃ y, extendsAll (laterOn s vault) y ∧ packed y H

theorem one_view (a : IsClosed C) (r : depicts C j₀ S) {q : P}
    (w : readable (deposit (Nodes.graph C (j₀ q))) W D)
    (d : take n '' D ≠ univ) :
    ∃ s z f H, passes (deposit (Nodes.graph C (j₀ q))) W s z f ∧
      meets C (j₀ q) s H ∧ ∀ i, take n (H i) ∈ take n '' D := by
  let A := deposit (Nodes.graph C (j₀ q))
  obtain ⟨R,h,l'⟩ := w n
  obtain ⟨U,b,u,f,p⟩ := most h
  have p' := (root h p).1
  rcases u with ⟨c,B,s,z⟩
  change c = true at p'
  subst c
  change ∀ t ∈ _, compatible _ (lit B s z) _ _ t at p
  obtain rfl := agree_bank h p b (by rwa [l'])
  obtain ⟨i,v⟩ := keep_choosing h p
  obtain rfl := exceptional (i:=i) (G:=Nodes.graph C (j₀ q)) ⟨_,v.2⟩
  have j := v.2
  rw [deposited] at j
  obtain ⟨y,t,l⟩ := branch_of a j
  obtain ⟨H,_,e⟩ := r.1 _ _ t
  refine ⟨s,z,f,H,fun i k => ⟨(p i k).1,(p i k).2.1,fun _ _ => mem_univ _⟩,⟨v.1,j,y,l,e⟩,fun i => ?_⟩
  have z' := forced h p b (branch_shift v.1 (along j l e) A A z n i)
  change take n z - take n (z-H i) ∈ R 0 at z'
  rwa [l',map_sub,sub_sub_cancel] at z'
end
end Lens

#print axioms Lens.branch_shift
#print axioms Lens.recorded
#print axioms Lens.lamp_only
#print axioms Lens.one_view
