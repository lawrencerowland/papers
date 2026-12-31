import AlbumCode
/-! Three special children test the graph, the chosen set of colours, and progress through an infinite clique. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}

def probe (u : Tag) (k : ℕ) : Hue := if address u.2.1 k then paint k else 0

def request (u : Tag) (k : ℕ) : Hue :=
  if u.1 = true ∧ pick u.2.2.1 (issue k) ∧ paint k ∈ challenge (issue k)
  then u.2.2.2 - paint k else if special u k then u.2.2.2 - render u.2.2.1 k else 0

def check (u : Tag) (k : ℕ) : Hue := fun r =>
  if u.1 = true → enough u.2.2.1 r k ∧ consistent u.2.1 u.2.2.1 k then 0 else 1

theorem probe_at (e : front k u = front k v) (d : j < k) : probe u j = probe v j := by
  obtain ⟨a,b,c⟩ := before j
  rw [probe,probe,address,address,(initial_part e).2.1 _ (a.trans_lt d)
    _ (b.trans_lt d) _ (c.trans_lt d)]

theorem check_at (e : front k u = front k v) (d : j < k) : check u j = check v j := by
  funext r
  simp only [check,(initial_part e).1,show enough u.2.2.1 r j ↔ enough v.2.2.1 r j from
    ⟨same_enough e d.le,same_enough e.symm d.le⟩,
    show consistent u.2.1 u.2.2.1 j ↔ consistent v.2.1 v.2.2.1 j from
    ⟨same_test e d.le,same_test e.symm d.le⟩]

theorem request_at (e : front k u = front k v) (d : j < k) :
    take k (request u j) = take k (request v j) := by
  simp only [request,(initial_part e).1,same_pick e ((before _).1.trans_lt d),
    same_special e d,same_render e d]
  split
  · rw [map_sub,map_sub,(initial_part e).2.2.2]
  · split
    · rw [map_sub,map_sub,(initial_part e).2.2.2]
    · rfl

theorem request_dark (A : Bank) (j : ℕ) : request (dark A) j = 0 := by simp [request,dark,special]
theorem check_dark (A : Bank) (j : ℕ) : check (dark A) j = 0 := by ext;simp [check,dark]
theorem probe_lit (A : Bank) (s : Word) (z : Hue) (j : ℕ) :
    probe (lit A s z) j = probe (dark A) j := rfl

theorem good_check (v : certified A s i) (r : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ t ≤ r, check (lit A s z) k t = 0 := by
  obtain ⟨K,q⟩ := passing v r
  refine ⟨K,fun k p t a => ?_⟩
  exact if_pos (fun _ => ⟨q k p t a,true_check v k⟩)

theorem decode_check (w : ∀ m n : ℕ, ∃ k ≥ n, ∃ r ≥ m, check (lit A s z) k r = 0) :
    ∃ i, certified A s i := by
  apply read_back
  intro m n
  obtain ⟨k,b,r,p,e⟩ := w m n
  refine ⟨k,b,r,p,?_⟩
  by_contra h
  simp [check,lit,h] at e

theorem use_chart (q : pick s i) (h : z ∈ challenge i) (A : Bank) (k : ℕ) :
    z - request (lit A s z) k ∈ challenge i := by
  rw [request]
  split
  · next b =>
      have t := one_pick q (show pick s (issue k) from b.2.1)
      change z - (z - paint k) ∈ challenge i
      rw [sub_sub_cancel,t]
      exact b.2.2
  · have b : ¬special (lit A s z) k := fun p => ordinary h ((one_pick q p.2.1).trans p.2.2)
    rwa [if_neg b,sub_zero]

end
end Lens

#print axioms Lens.probe_at
#print axioms Lens.check_at
#print axioms Lens.request_at
#print axioms Lens.request_dark
#print axioms Lens.check_dark
#print axioms Lens.probe_lit
#print axioms Lens.good_check
#print axioms Lens.decode_check
#print axioms Lens.use_chart
