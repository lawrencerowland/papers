import SquareGraph
/-! On an actual clique there is a single branch extending every selected prefix. Conversely any prescribed branch can be selected. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}

open Nodes
def extendsAll (J : Set ℕ) (y : Baire) :=
  ∀ t ∈ J, Agree (node t).1 (read (node t)) y

theorem arbitrarily_far (h : Clique (graph C o) J) (n : ℕ) : ∃ t ∈ J, n ≤ (node t).1 := by
  induction n with
  | zero =>
    obtain ⟨t,b,_⟩ := h.1 0
    exact ⟨t,b,by omega⟩
  | succ n ih =>
    obtain ⟨t,b,w⟩ := ih
    obtain ⟨j,p,d⟩ := h.1 (t+1)
    have e : Edge C o t j := of_decide_eq_true (h.2 t b j p d)
    exact ⟨j,p,lt_of_le_of_lt w e.1⟩

theorem all_read (h : Clique (graph C o) J) (a : i ∈ J) (b : j ∈ J)
    (r : t < (node i).1) (l : t < (node j).1) :
    read (node i) t = read (node j) t := by
  have d (i j : ℕ) (a : i ∈ J) (b : j ∈ J) (q : i < j) (r : t < (node i).1) :
      read (node i) t = read (node j) t := by
    have e : Edge C o i j := of_decide_eq_true (h.2 i a j b q)
    exact e.2.1 _ r
  rcases lt_trichotomy i j with e|rfl|e
  · exact d i j a b e r
  · rfl
  · exact (d j i b a e l).symm

theorem branch_of (d : IsClosed C) (h : Clique (graph C o) J) :
    ∃ y, (o,y) ∈ C ∧ extendsAll J y := by
  choose f p e using fun n => arbitrarily_far h (n+1)
  let y := fun n => read (node (f n)) n
  have w : extendsAll J y := fun _ b _ v => all_read h b (p _) v (e _)
  refine ⟨y,(closed_test d o y).mpr ?_,w⟩
  intro n
  obtain ⟨j,a,b⟩ := h.1 (f n + 1)
  have g : Edge C o (f n) j := of_decide_eq_true (h.2 _ (p n) _ a b)
  obtain ⟨q,r,t,c,l⟩ := g.2.2
  have z : n < (node j).1 := lt_trans (e n) g.1
  exact ⟨q,r,t,fun _ v => c _ (v.trans z),fun i v =>
    (l i (v.trans z)).trans (w _ a _ (v.trans z))⟩

theorem select_branch (a : (o,y₀) ∈ C) (i : ℕ) :
    ∃ s, pick s i ∧ Clique (graph C o) (laterOn s i) ∧ extendsAll (laterOn s i) y₀ := by
  obtain ⟨b,l,u⟩ := represented (cut y₀ 0) (i+1)
  obtain ⟨f,e,g⟩ := chain b (fun n j k => j+1 ≤ k ∧ node k = cut y₀ (n+1))
    (fun n j => represented (cut y₀ (n+1)) (j+1))
  have w : StrictMono f := strictMono_nat_of_lt_succ (fun n => (g n).1)
  have r : ∀ n, node (f n) = cut y₀ n := by
    rintro (_|n)
    · rwa [e]
    · exact (g n).2
  let s := fun t => decide (t = i ∨ t ∈ range f)
  have v (n : ℕ) : i < f n := by
    have t := w.monotone (Nat.zero_le n)
    omega
  have t : laterOn s i = range f := by
    ext j
    constructor
    · exact fun h => (of_decide_eq_true h.2).resolve_left h.1.ne'
    · rintro ⟨n,rfl⟩
      exact ⟨v n,decide_eq_true (Or.inr (mem_range_self _))⟩
  refine ⟨s,⟨by simp [s],fun j p => ?_⟩,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨n,rfl⟩ := (of_decide_eq_true h).resolve_left p.ne
    exact (v n).not_le p.le
  rw [t]
  refine ⟨⟨fun n => ⟨_,mem_range_self n,w.id_le n⟩,?_⟩,?_⟩
  · rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ h
    apply decide_eq_true
    unfold Edge
    rw [r,r]
    have b : m < n := w.lt_iff_lt.mp h
    refine ⟨b,?_,o,y₀,a,fun _ _ => rfl,?_⟩
    · change Agree m _ _
      intro j p
      rw [cut_read y₀ p,cut_read y₀ (p.trans b)]
    · change Agree n _ _
      exact fun _ q => (cut_read y₀ q).symm
  · rintro _ ⟨n,rfl⟩
    rw [r]
    exact fun _ q => cut_read _ q
end
end Lens

#print axioms Lens.arbitrarily_far
#print axioms Lens.all_read
#print axioms Lens.branch_of
#print axioms Lens.select_branch
