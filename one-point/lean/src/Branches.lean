import GraphCode
import Mathlib.Logic.Equiv.List

/-!
A continuous reduction from projections of closed sets of Baire
space to infinite cliques. Repeated indices for prefixes let us
require strictly increasing lengths in index order.
-/
namespace Blue
noncomputable section
open Set Filter Function Topology Classical

abbrev Baire := ℕ → ℕ
abbrev ClosedInput := Set (Baire × Baire)
def project (C : ClosedInput) := {x | ∃ y, (x,y) ∈ C}
def Agree (n : ℕ) (x y : Baire) := ∀ i < n, x i = y i
def Near (C : ClosedInput) (x y : Baire) (n : ℕ) :=
  ∃ u v, (u,v) ∈ C ∧ Agree n u x ∧ Agree n v y

theorem cylinder_inside {U : Set Baire} {x : Baire} (o : IsOpen U) (a : x ∈ U) :
    ∃ n, ∀ y, Agree n y x → y ∈ U := by
  obtain ⟨D,⟨z,k,rfl⟩,b,c⟩ := (PiNat.isTopologicalBasis_cylinders
    (fun _ => ℕ)).mem_nhds_iff.mp (o.mem_nhds a)
  refine ⟨k,fun y e => c ?_⟩
  rw [←PiNat.mem_cylinder_iff_eq.mp b]
  exact e

theorem closed_test {C : ClosedInput} (h : IsClosed C) (x y : Baire) :
    (x,y) ∈ C ↔ ∀ n, Near C x y n := by
  refine ⟨fun p _ => ⟨x,y,p,fun _ _ => rfl,fun _ _ => rfl⟩,fun p => ?_⟩
  by_contra e
  obtain ⟨U,V,a,b,c,d,q⟩ := isOpen_prod_iff.mp h.isOpen_compl x y e
  obtain ⟨m,f⟩ := cylinder_inside a c
  obtain ⟨n,g⟩ := cylinder_inside b d
  obtain ⟨u,v,l,r,s⟩ := p (m+n)
  exact (q (show (u,v) ∈ U ×ˢ V from
    ⟨f u (fun i j => r i (by omega)),g v (fun i j => s i (by omega))⟩)) l

theorem prefix_continuous {Y : Type*} [TopologicalSpace Y] {f : Baire → Y}
    (e : ∀ x, ∃ k, ∀ y, Agree k y x → f y = f x) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨k,p⟩ := e x
  have g : f =ᶠ[𝓝 x] fun _ => f x :=
    eventually_of_mem ((PiNat.isOpen_cylinder (fun _ => ℕ) x k).mem_nhds
      (PiNat.self_mem_cylinder _ _)) p
  exact (tendsto_congr' g).mpr tendsto_const_nhds

namespace Nodes

abbrev Node := Σ n : ℕ, Fin n → ℕ
def cut (x : Baire) (n : ℕ) : Node := ⟨n,fun i => x i.val⟩
def read (v : Node) : Baire := fun i => if h : i < v.1 then v.2 ⟨i,h⟩ else 0
def node (i : ℕ) : Node :=
  (Encodable.decode (Nat.unpair i).2).getD (cut (fun _ => 0) 0)

theorem represented (v : Node) (a : ℕ) : ∃ i ≥ a, node i = v :=
  ⟨Nat.pair a (Encodable.encode v),Nat.left_le_pair _ _,by simp [node,Encodable.encodek]⟩

theorem cut_read (x : Baire) {i n : ℕ} (p : i < n) : read (cut x n) i = x i := by
  simp [read,cut,p]

def Edge (C : ClosedInput) (x : Baire) (i j : ℕ) :=
  (node i).1 < (node j).1 ∧ Agree (node i).1 (read (node i)) (read (node j)) ∧
  Near C x (read (node j)) (node j).1

def graph (C : ClosedInput) (x : Baire) : Graph := fun i j => decide (Edge C x i j)

theorem finite_read (C : ClosedInput) (x y : Baire) (i j : ℕ)
    (p : Agree (node j).1 x y) : graph C x i j = graph C y i j := by
  have a : Near C x (read (node j)) (node j).1 ↔ Near C y (read (node j)) (node j).1 := by
    constructor
    · rintro ⟨u,v,e,g,h⟩
      exact ⟨u,v,e,fun i l => (g i l).trans (p i l),h⟩
    · rintro ⟨u,v,e,g,h⟩
      exact ⟨u,v,e,fun i l => (g i l).trans (p i l).symm,h⟩
  apply Bool.eq_iff_iff.mpr
  simp only [graph,decide_eq_true_eq,Edge,a]

theorem branch_clique {C : ClosedInput} {x : Baire} (p : x ∈ project C) :
    HasClique (graph C x) := by
  obtain ⟨y,z⟩ := p
  obtain ⟨a,_,u⟩ := represented (cut y 0) 0
  obtain ⟨f,e,g⟩ := chain a (fun n i j => i+1 ≤ j ∧ node j = cut y (n+1))
    (fun n i => represented (cut y (n+1)) (i+1))
  have w : StrictMono f := strictMono_nat_of_lt_succ (fun n => (g n).1)
  have r : ∀ n, node (f n) = cut y n := by
    rintro (_|n)
    · rwa [e]
    · exact (g n).2
  refine ⟨Set.range f,fun n => ⟨f n,mem_range_self _,w.id_le n⟩,?_⟩
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ h
  apply decide_eq_true
  unfold Edge
  rw [r,r]
  have b : m < n := w.lt_iff_lt.mp h
  refine ⟨b,?_,x,y,z,fun _ _ => rfl,?_⟩
  · change Agree m _ _
    intro i p
    rw [cut_read y p,cut_read y (p.trans b)]
  · change Agree n _ _
    exact fun i q => (cut_read y q).symm

theorem clique_branch {C : ClosedInput} (o : IsClosed C) {x : Baire}
    (p : HasClique (graph C x)) : x ∈ project C := by
  obtain ⟨J,u,q⟩ := p
  obtain ⟨a,e,_⟩ := u 0
  obtain ⟨f,h,w⟩ := chain a (fun _ i j => j ∈ J ∧ i+1 ≤ j) (fun _ i => u (i+1))
  have v : StrictMono f := strictMono_nat_of_lt_succ (fun n => (w n).2)
  have fj : ∀ i, f i ∈ J := by
    rintro (_|i)
    · rwa [h]
    · exact (w i).1
  have edge : ∀ i j, i < j → Edge C x (f i) (f j) :=
    fun i j l => of_decide_eq_true (q _ (fj i) _ (fj j) (v l))
  have lengths : StrictMono (fun n => (node (f n)).1) := fun _ _ l => (edge _ _ l).1
  let y : Baire := fun i => read (node (f (i+1))) i
  refine ⟨y,(closed_test o x y).mpr ?_⟩
  intro n
  obtain ⟨_,_,a,b,c,d,g⟩ := edge n (n+1) (Nat.lt_succ_self _)
  have z : n+1 ≤ (node (f (n+1))).1 := lengths.id_le _
  refine ⟨a,b,c,fun i l => d i (by omega),?_⟩
  intro i l
  have r : i+1 ≤ (node (f (i+1))).1 := lengths.id_le _
  exact (g i (by omega)).trans ((edge (i+1) (n+1) (by omega)).2.1 i r).symm

def code (D : Scale) (Z : PairSeq) (C : ClosedInput) (x : Baire) : Word :=
  fun n => decide (n ∈ D.encode Z (graph C x))

theorem continuous_code (D : Scale) (Z : PairSeq) (C : ClosedInput) :
    Continuous (code D Z C) := by
  apply continuous_pi
  intro n
  apply prefix_continuous
  intro x
  refine ⟨(Finset.range (n+1)).sup (fun j => (node j).1),fun y h => ?_⟩
  have v : ∀ i j, i < j → j ≤ n → graph C y i j = graph C x i j := by
    intro i j _ l
    have t := Finset.le_sup (f:=fun j => (node j).1)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le l))
    exact finite_read _ _ _ _ _ (fun r u => h r (u.trans_le t))
  simp only [code,D.local_code Z v]

end Nodes
end
end Blue

#print axioms Blue.cylinder_inside
#print axioms Blue.closed_test
#print axioms Blue.prefix_continuous
#print axioms Blue.Nodes.represented
#print axioms Blue.Nodes.cut_read
#print axioms Blue.Nodes.finite_read
#print axioms Blue.Nodes.branch_clique
#print axioms Blue.Nodes.clique_branch
#print axioms Blue.Nodes.continuous_code
