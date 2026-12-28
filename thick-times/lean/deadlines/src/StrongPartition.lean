import Windows

/- Put successive windows in disjoint intervals. Any infinite
   subsequence retains the deadline property. This gives a
   partition all of whose cells have a compact description. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}
open TopologicalSpace Topology
namespace Regular
variable {C : Set Word} {F : ℕ → Set Word}
open scoped Classical

def place (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => d (place d i) + 2 * place d i + 1

theorem rises (d : ℕ → ℕ) : StrictMono (place d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [place]
  omega

def band (d : ℕ → ℕ) (J : Set ℕ) :=
  {t | ∃ i ∈ J, place d i ≤ t ∧ t < place d (i+1)}

theorem thinning {d : ℕ → ℕ} (q : found A d) (p : ∀ k, ∃ i ≥ k, i ∈ J) :
    timed (A ∩ band d J) := by
  choose i b w using p
  refine ⟨fun n => d (place d (i n)),fun S s => ?_⟩
  obtain ⟨h,k,g⟩ := q S s
  refine ⟨h,k+h+1,fun n l => ?_⟩
  have v : n ≤ place d (i n) := (b n).trans ((rises d).id_le _)
  obtain ⟨t,e,c,r⟩ := g (place d (i n)) (by omega)
  refine ⟨t,by omega,c,fun j y => ?_⟩
  obtain ⟨u,z,m,a,f⟩ := r j (by omega)
  exact ⟨u,z,m,⟨a,i n,w n,by omega,by rw [place];omega⟩,f⟩

theorem larger {d : ℕ → ℕ} (q : found A d) (a : A ⊆ B) : found B d := by
  intro S s
  obtain ⟨h,k,e⟩ := q S s
  refine ⟨h,k,fun n l => ?_⟩
  obtain ⟨t,b,c,w⟩ := e n l
  refine ⟨t,b,c,fun j v => ?_⟩
  obtain ⟨u,g,z,p,f⟩ := w j v
  exact ⟨u,g,z,a p,f⟩

theorem timed_thick (a : timed A) : DynamicallyThick A := by
  intro E top comp metr T c l x U u v
  obtain ⟨d,e⟩ := a
  have p : DynamicallySyndetic (visits T x U) :=
    ⟨E,top,comp,metr,T,c,l,x,U,u,v,Subset.refl _⟩
  obtain ⟨h,k,g⟩ := e _ p
  obtain ⟨t,_,_,f⟩ := g (k+1) (by omega)
  obtain ⟨b,_,_,j,r⟩ := f 0 (by omega)
  exact ⟨b,j,r⟩

theorem split (a : timed A) : ∃ G : ℕ → Set ℕ, (⋃ n, G n) = A ∧
    Pairwise (fun n m => Disjoint (G n) (G m)) ∧
    (∀ n, DynamicallyThick (G n) ∧ CompactDescription (G n)) := by
  obtain ⟨d,q⟩ := a
  let G := fun n => A ∩ band d {k | (Nat.unpair k).1 = n}
  refine ⟨G,?_,?_,fun n => ?_⟩
  · ext t
    rw [mem_iUnion]
    refine ⟨fun ⟨_,e⟩ => e.1,fun h => ?_⟩
    have g : ∃ n, t < place d n := ⟨t+1,lt_of_lt_of_le (by omega) ((rises d).id_le _)⟩
    have u := Nat.find_spec g
    cases z : Nat.find g with
    | zero => rw [z,place] at u;omega
    | succ i =>
      have r := Nat.find_min g (show i < Nat.find g by omega)
      rw [z] at u
      exact ⟨(Nat.unpair i).1,h,i,rfl,by omega,u⟩
  · intro n m l
    refine disjoint_left.mpr ?_
    rintro t ⟨_,i,y,v,b⟩ ⟨_,j,z,g,r⟩
    have : i = j := by
      rcases lt_trichotomy i j with u|u|u
      · have := (rises d).monotone (show i+1 ≤ j by omega)
        omega
      · exact u
      have := (rises d).monotone (show j+1 ≤ i by omega)
      omega
    subst j
    exact l (Eq.trans (Eq.symm y) z)
  have g : timed (G n) := thinning q (fun k => ⟨Nat.pair n k,Nat.right_le_pair _ _,by simp⟩)
  exact ⟨timed_thick g,criterion.mpr g⟩

end Regular
end ThickTimes

#print axioms ThickTimes.Regular.rises
#print axioms ThickTimes.Regular.thinning
#print axioms ThickTimes.Regular.larger
#print axioms ThickTimes.Regular.timed_thick
#print axioms ThickTimes.Regular.split
