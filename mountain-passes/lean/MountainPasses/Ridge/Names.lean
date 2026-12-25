import MountainPasses.Ridge.Traversal

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

variable {L V : Type}

namespace Tree

variable {T l r : Tree L V} {a c : L} {v w : V} {p q : V → ℝ}

variable {h : ℝ → ℝ} {s : L ⊕ V → ℂ} {u : L → ℝ → ℝ} {f : ℂ → ℝ} {t : ℝ}

/-- Relabel the ordered construction by the two traversals of the tree. -/
def Ordered (hn : T.Named) (h : ℝ → ℝ) (p : V → ℝ) (s : L ⊕ V → ℂ)
    (u : L → ℝ → ℝ) (f : ℂ → ℝ) : Prop :=
  Realises h (p ∘ hn.node) (s ∘ hn.label) (u ∘ hn.tip) f

def orders (p : V → ℝ) : Set (V → ℝ) :=
  {q | (∀ v, q v ∈ Ioo (0:ℝ) 1) ∧ ∀ v w, p v < p w → q v < q w}

theorem distinct (hp : Function.Injective p) (hq : q ∈ orders p) : Function.Injective q := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (hp.ne hne) with he|he
  · exact (hq.2 _ _ he).ne hij
  exact (hq.2 _ _ he).ne hij.symm

namespace Named
variable (hn : T.Named)

theorem member (hq : q ∈ orders p) : q ∘ hn.node ∈ chamber (p ∘ hn.node) :=
  ⟨fun _ => hq.1 _,fun _ _ he => hq.2 _ _ he⟩

theorem label_tip (a : L) : hn.label (.inl (hn.tip.symm a)) = .inl a :=
  congrArg Sum.inl (hn.tip.apply_symm_apply a)

theorem label_node (v : V) : hn.label (.inr (hn.node.symm v)) = .inr v :=
  congrArg Sum.inr (hn.node.apply_symm_apply v)

theorem ancestor_gap (hp : T.Rising p) (hi : Function.Injective p) (ha : T.LCA a c v) :
    hn.node.symm v ∈ between (hn.tip.symm a) (hn.tip.symm c) := by
  obtain ⟨j,hj,he⟩ := (hn.lowest hp ha).1
  have hh := hn.node.symm_apply_eq.mpr (hi he).symm
  exact hh.symm ▸ hj

theorem contact {n : ℕ} {b : Fin n → ℝ} {S : Mark n → ℂ} {U : Fin (n+1) → ℝ → ℝ}
    (H : Realises h b S U f) {i j : Fin (n+1)} {k : Fin n} (hb : b k ∈ Icc (0:ℝ) 1)
    (hk : k ∈ between i j) (hl : IsLeast (b '' between i j) (b k)) :
    S (.inr k) ∈ connectedComponentIn (MountainPasses.high f (b k)) (S (.inl i)) := by
  have ht : together b (b k) i k.castSucc := by
    intro u hu
    apply hl.2
    refine ⟨u,?_,rfl⟩
    simp only [between,mem_setOf_eq,Fin.coe_castSucc] at hk hu ⊢
    omega
  rw [connectedComponentIn_eq ((H.joined _ hb _ _).mpr ht)]
  exact (H.contact k).1

variable (H : Ordered hn h p s u f)
include H

theorem reads (hp : T.Rising p) (ht : t ∈ Icc (0:ℝ) 1) (a c : L) :
    s (.inl c) ∈ connectedComponentIn (MountainPasses.high f t) (s (.inl a)) ↔
    a = c ∨ ∃ v, T.LCA a c v ∧ t ≤ p v := by
  have he := Realises.joined H t ht (hn.tip.symm a) (hn.tip.symm c)
  simp only [Function.comp_apply,hn.label_tip] at he
  rw [he]
  by_cases hne : a = c
  · subst c
    exact iff_of_true (by intro j hj;omega) (Or.inl rfl)
  rw [or_iff_right hne]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := exists_lca (hn.tips_all a) (hn.tips_all c) hne
    exact ⟨v,hv,(meeting (hn.lowest hp hv) t).mp h⟩
  rintro ⟨v,hv,h⟩
  exact (meeting (hn.lowest hp hv) t).mpr h

theorem meets (hp : T.Rising p) (hi : Function.Injective p) (hv : p v ∈ Icc (0:ℝ) 1)
    (ha : T.LCA a c v) :
    s (.inr v) ∈ connectedComponentIn (MountainPasses.high f (p v)) (s (.inl a)) := by
  have he : (p ∘ hn.node) (hn.node.symm v) = p v := by simp
  have hh := contact H (by rw [he];exact hv) (hn.ancestor_gap hp hi ha)
    (by rw [he];exact hn.lowest hp ha)
  rw [he] at hh
  simpa only [Function.comp_apply,hn.label_tip,hn.label_node] using hh

theorem trip (hp : T.Rising p) (ha : T.LCA a c v) :
    IsGreatest (minima f (s (.inl a)) (s (.inl c))) (p v) ∧
      InteriorPass f (s (.inl a)) (s (.inl c)) (p v) := by
  obtain ⟨x,hx,hm,hp'⟩ := Realises.walk H (hn.tip.symm a) (hn.tip.symm c)
    (hn.tip.symm.injective.ne (ha.ne hn.tips_once))
  rw [hx.unique (hn.lowest hp ha)] at hm hp'
  simpa only [Function.comp_apply,hn.label_tip] using And.intro hm hp'

end Named

open Classical in
def weights [Fintype L] (s : L ⊕ V → ℂ) (u : L → ℝ → ℝ) (C : Set ℂ) (y : ℝ) :=
  ∑ a : L, if s (.inl a) ∈ C then u a y else 0

theorem Named.sum_weights [Fintype L] (hn : T.Named) (s : L ⊕ V → ℂ) (u : L → ℝ → ℝ)
    (C : Set ℂ) (y : ℝ) :
    ∑ i ∈ leaves (s ∘ hn.label) C, (u ∘ hn.tip) i y = weights s u C y := by
  classical
  rw [leaves,Finset.sum_filter,weights,← hn.tip.sum_comp]
  rfl

end Tree
end MountainPasses.Ridge
