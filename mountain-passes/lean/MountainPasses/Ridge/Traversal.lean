import MountainPasses.Ridge.Tree

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

variable {L V : Type}

namespace Tree

variable {T l r : Tree L V} {a c : L} {v w : V} {p q : V → ℝ} {i j k : ℕ}

def splits (i j k : ℕ) := (i ≤ k ∧ k < j) ∨ (j ≤ k ∧ k < i)

structure Bottom (T : Tree L V) (p : V → ℝ) (i j : ℕ) (v : V) : Prop where
  occurs : ∃ k, splits i j k ∧ T.nodes[k]? = some v
  least : ∀ k w, splits i j k → T.nodes[k]? = some w → p v ≤ p w

theorem left_tip (h : (l.tips ++ r.tips).Nodup) (ha : a ∈ l.tips)
    (he : (l.tips ++ r.tips)[i]? = some a) : i < l.tips.length ∧ l.tips[i]? = some a := by
  rcases lt_or_ge i l.tips.length with hi|hi
  · exact ⟨hi,(List.getElem?_append_left hi).symm.trans he⟩
  rw [List.getElem?_append_right hi] at he
  exact ((List.nodup_append.mp h).2.2 a ha a (List.mem_of_getElem? he) rfl).elim

theorem right_tip (h : (l.tips ++ r.tips).Nodup) (ha : a ∈ r.tips)
    (he : (l.tips ++ r.tips)[i]? = some a) :
    l.tips.length ≤ i ∧ r.tips[i-l.tips.length]? = some a := by
  rcases lt_or_ge i l.tips.length with hi|hi
  · rw [List.getElem?_append_left hi] at he
    exact ((List.nodup_append.mp h).2.2 a (List.mem_of_getElem? he) a ha rfl).elim
  exact ⟨hi,(List.getElem?_append_right hi).symm.trans he⟩

theorem root_node (l r : Tree L V) (v : V) : (fork l v r).nodes[l.nodes.length]? = some v := by
  rw [nodes,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem right_node (l r : Tree L V) (v : V) (hk : l.tips.length ≤ k) :
    (fork l v r).nodes[k]? = r.nodes[k-l.tips.length]? := by
  rw [l.count] at hk ⊢
  rw [nodes,List.getElem?_append_right (by omega : l.nodes.length ≤ k),
    show k-l.nodes.length = k-(l.nodes.length+1)+1 by omega]
  rfl

theorem root_bottom (hp : (fork l v r).Rising p) (h : splits i j l.nodes.length) :
    Bottom (fork l v r) p i j v := by
  refine ⟨⟨_,h,root_node _ _ _⟩,?_⟩
  intro k w _ hw
  have hm := List.mem_of_getElem? hw
  rw [nodes,List.mem_append,List.mem_cons] at hm
  rcases hm with hw|rfl|hw
  · exact (hp.1 w hw).le
  · exact le_rfl
  exact (hp.2.1 w hw).le

theorem left_bottom (hi : i < l.tips.length) (hj : j < l.tips.length) (h : Bottom l p i j w) :
    Bottom (fork l v r) p i j w := by
  have hs (k) (hh : splits i j k) : k < l.nodes.length := by
    rw [l.count] at hi hj
    unfold splits at hh
    omega
  obtain ⟨k,hk,he⟩ := h.occurs
  refine ⟨⟨k,hk,?_⟩,?_⟩
  · rw [nodes,List.getElem?_append_left (hs k hk),he]
  intro k v hk hv
  rw [nodes,List.getElem?_append_left (hs k hk)] at hv
  exact h.least k v hk hv

theorem right_bottom (hi : l.tips.length ≤ i) (hj : l.tips.length ≤ j)
    (h : Bottom r p (i-l.tips.length) (j-l.tips.length) w) :
    Bottom (fork l v r) p i j w := by
  obtain ⟨k,hk,he⟩ := h.occurs
  unfold splits at hk
  refine ⟨⟨k+l.tips.length,by unfold splits;omega,?_⟩,?_⟩
  · rw [right_node _ _ _ (by omega : l.tips.length ≤ k+l.tips.length),
      Nat.add_sub_cancel,he]
  intro m a hm ha
  unfold splits at hm
  rw [right_node _ _ _ (by omega : l.tips.length ≤ m)] at ha
  exact h.least _ a (by unfold splits;omega) ha

/-- The lowest intervening mark really is the lowest common ancestor.
The proof follows the two leaves down the labelled tree. -/
theorem LCA.bottom (h : T.LCA a c v) (hn : T.tips.Nodup) (hp : T.Rising p)
    (hi : T.tips[i]? = some a) (hj : T.tips[j]? = some c) : T.Bottom p i j v := by
  induction h generalizing i j with
  | @across l r a c v ha hc =>
    have h1 := (left_tip hn ha hi).1
    have h2 := (right_tip hn hc hj).1
    exact root_bottom hp (Or.inl (by rw [l.count] at h1 h2;omega))
  | @back l r a c v ha hc =>
    have h1 := (right_tip hn ha hi).1
    have h2 := (left_tip hn hc hj).1
    exact root_bottom hp (Or.inr (by rw [l.count] at h1 h2;omega))
  | left h ih =>
    obtain ⟨hi',hi⟩ := left_tip hn h.members.1 hi
    obtain ⟨hj',hj⟩ := left_tip hn h.members.2 hj
    exact left_bottom hi' hj' (ih (List.nodup_append.mp hn).1 hp.2.2.1 hi hj)
  | right h ih =>
    obtain ⟨hi',hi⟩ := right_tip hn h.members.1 hi
    obtain ⟨hj',hj⟩ := right_tip hn h.members.2 hj
    exact right_bottom hi' hj' (ih (List.nodup_append.mp hn).2.1 hp.2.2.2 hi hj)

theorem Named.lowest (hn : T.Named) (hp : T.Rising p) (h : T.LCA a c v) :
    IsLeast ((p ∘ hn.node) '' between (hn.tip.symm a) (hn.tip.symm c)) (p v) := by
  have he (a) : T.tips[(hn.tip.symm a).val]? = some a := by rw [hn.at_tip,Equiv.apply_symm_apply]
  have hx := h.bottom hn.tips_once hp (he a) (he c)
  obtain ⟨k,hk,hv⟩ := hx.occurs
  obtain ⟨hlt,heq⟩ := List.getElem?_eq_some_iff.mp hv
  refine ⟨⟨⟨k,hlt⟩,hk,congrArg p heq⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact hx.least _ _ hj (hn.at_node j)

theorem Named.unique (hn : T.Named) (hp : T.Rising p) (hi : Function.Injective p)
    (h : T.LCA a c v) (h' : T.LCA a c w) : v = w :=
  hi ((hn.lowest hp h).unique (hn.lowest hp h'))

end Tree
end MountainPasses.Ridge
