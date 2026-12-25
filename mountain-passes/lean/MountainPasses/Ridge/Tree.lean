import MountainPasses.Ridge.InOrder

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

variable {L V : Type}

/-- A rooted full binary tree. Either order for the two children is allowed.
The leaf and internal vertex names are independent arbitrary types. -/
inductive Tree (L V : Type) where
  | leaf (a : L)
  | fork (left : Tree L V) (v : V) (right : Tree L V)

namespace Tree

def tips : Tree L V → List L
  | leaf a => [a]
  | fork l _ r => l.tips ++ r.tips

def nodes : Tree L V → List V
  | leaf _ => []
  | fork l v r => l.nodes ++ v :: r.nodes

structure Named (T : Tree L V) : Prop where
  tips_once : T.tips.Nodup
  tips_all : ∀ i, i ∈ T.tips
  nodes_once : T.nodes.Nodup
  nodes_all : ∀ j, j ∈ T.nodes

/-- Each parent is strictly lower than all its internal descendants. -/
def Rising (p : V → ℝ) : Tree L V → Prop
  | leaf _ => True
  | fork l v r =>
    (∀ w ∈ l.nodes, p v < p w) ∧ (∀ w ∈ r.nodes, p v < p w) ∧ Rising p l ∧ Rising p r

/-- The lowest common ancestor of two leaves is the fork at which
they first lie in different child trees, starting at the root. -/
inductive LCA : Tree L V → L → L → V → Prop
  | across {l r : Tree L V} {a c : L} {v : V} (ha : a ∈ l.tips) (hc : c ∈ r.tips) :
      LCA (fork l v r) a c v
  | back {l r : Tree L V} {a c : L} {v : V} (ha : a ∈ r.tips) (hc : c ∈ l.tips) :
      LCA (fork l v r) a c v
  | left {l r : Tree L V} {a c : L} {v w : V} (h : LCA l a c w) :
      LCA (fork l v r) a c w
  | right {l r : Tree L V} {a c : L} {v w : V} (h : LCA r a c w) :
      LCA (fork l v r) a c w

variable {T : Tree L V} {a c : L} {v : V} {p q : V → ℝ}

theorem count (T : Tree L V) : T.tips.length = T.nodes.length + 1 := by
  induction T with
  | leaf => rfl
  | fork l v r hl hr =>
    simp only [tips,nodes,List.length_append,List.length_cons];omega

theorem Rising.change (h : T.Rising p) (he : ∀ i j, p i < p j → q i < q j) :
    T.Rising q := by
  induction T with
  | leaf => trivial
  | fork l v r hl hr =>
    exact ⟨fun i hi => he _ _ (h.1 _ hi),fun i hi => he _ _ (h.2.1 _ hi),
      hl h.2.2.1,hr h.2.2.2⟩

theorem LCA.members (h : T.LCA a c v) : a ∈ T.tips ∧ c ∈ T.tips := by
  induction h with
  | across ha hc => exact ⟨List.mem_append_left _ ha,List.mem_append_right _ hc⟩
  | back ha hc => exact ⟨List.mem_append_right _ ha,List.mem_append_left _ hc⟩
  | left _ ih => exact ⟨List.mem_append_left _ ih.1,List.mem_append_left _ ih.2⟩
  | right _ ih => exact ⟨List.mem_append_right _ ih.1,List.mem_append_right _ ih.2⟩

theorem LCA.ne (h : T.LCA a c v) (hn : T.tips.Nodup) : a ≠ c := by
  induction h with
  | across ha hc => exact (List.nodup_append.mp hn).2.2 _ ha _ hc
  | back ha hc => exact ((List.nodup_append.mp hn).2.2 _ hc _ ha).symm
  | left _ ih => exact ih (List.nodup_append.mp hn).1
  | right _ ih => exact ih (List.nodup_append.mp hn).2.1

theorem exists_lca (ha : a ∈ T.tips) (hc : c ∈ T.tips) (hne : a ≠ c) :
    ∃ v, T.LCA a c v := by
  induction T with
  | leaf =>
    simp only [tips,List.mem_singleton] at ha hc
    exact (hne (ha.trans hc.symm)).elim
  | fork l v r hl hr =>
    rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨w,hw⟩ := hl ha hc
      exact ⟨w,.left hw⟩
    · exact ⟨v,.across ha hc⟩
    · exact ⟨v,.back ha hc⟩
    obtain ⟨w,hw⟩ := hr ha hc
    exact ⟨w,.right hw⟩

def enumerate {α : Type} (xs : List α) (hn : xs.Nodup) (ha : ∀ x, x ∈ xs) :
    Fin xs.length ≃ α :=
  Equiv.ofBijective xs.get ⟨fun _ _ h => hn.get_inj_iff.mp h,fun x => by
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (ha x)
    exact ⟨⟨i,hi⟩,he⟩⟩

def Named.tip (h : T.Named) : Fin (T.nodes.length+1) ≃ L :=
  (finCongr T.count.symm).trans (enumerate T.tips h.tips_once h.tips_all)

def Named.node (h : T.Named) : Fin T.nodes.length ≃ V :=
  enumerate T.nodes h.nodes_once h.nodes_all

def Named.label (h : T.Named) : Mark T.nodes.length ≃ L ⊕ V :=
  Equiv.sumCongr h.tip h.node

theorem Named.at_tip (h : T.Named) (i : Fin (T.nodes.length+1)) :
    T.tips[i.val]? = some (h.tip i) := by
  rw [List.getElem?_eq_getElem (show i.val < T.tips.length by rw [T.count];exact i.isLt)];rfl

theorem Named.at_node (h : T.Named) (j : Fin T.nodes.length) :
    T.nodes[j.val]? = some (h.node j) := by rw [List.getElem?_eq_getElem j.isLt];rfl

end Tree
end MountainPasses.Ridge
