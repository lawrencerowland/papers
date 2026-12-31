import LensMaximum
/-! A common relative colour shift on arbitrarily long intervals compels its negative at a maximal fitting label. This applies to all graph and colour instructions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : ℕ → Set (Chips n)}
variable {C : Finset (Chips n)} {d : Chips n}

def shiftSeen (A : Bank) (u : Tag) (d : Chips n) :=
  many (fun t => 0 < t ∧ take n (reel u t).2.2 = take n (reel (dark A) t).2.2 + d)

theorem more (h : supported A R W) (e : ∀ t ∈ W, compatible R u f C t) (q : shiftSeen A u d) :
    arises A R W (insert 0 (moves d C)) := by
  apply enough_room h
  intro m
  obtain ⟨t,p'⟩ := q m
  refine ⟨t,fun j b a => ?_⟩
  obtain ⟨l,v⟩ := p' j b
  have y := h.2.2 _ a l
  refine ⟨y.1,fun c r => ?_⟩
  rcases Finset.mem_insert.mp r with rfl|p
  · rw [add_zero];exact y.2
  · obtain ⟨z,s,rfl⟩ := Finset.mem_image.mp p
    have w := (e _ a).2.2 z s
    rwa [v,add_assoc] at w

theorem forced (h : supported A R W) (e : ∀ t ∈ W, compatible R u f C t)
    (m : largest R W C) (q : shiftSeen A u d) :
    take n u.2.2.2 - d ∈ R 0 := by
  rw [sub_eq_add_neg]
  exact (root h e).2 _ (mandatory m (more h e q))

theorem question_shift (z : Hue) (h : pick s i) (w : sample j ∈ challenge i)
    (A B : Bank) (n : ℕ) : shiftSeen A (lit B s z) (take n (z - sample j)) := by
  intro m
  obtain ⟨k,r,q,_,_,b⟩ := later i 0 0 j m
  refine ⟨p k*3,fun l v => ?_⟩
  have d := v.trans_le r |>.trans (grows k)
  have t : request (lit B s z) k = z - sample j := by
    rw [request,q,b,if_pos ⟨rfl,h,w⟩];rfl
  refine ⟨by have := pos k;omega,?_⟩
  rw [signal _ d,signal _ d,t,request_dark,plain]
  exact map_add _ _ _

theorem digit_shift (j i a b : ℕ) (z : Hue) (s : Word) (A B : Bank) (n : ℕ) :
    shiftSeen A (lit B s z)
      (take n ((if B i a b then sample j else 0) - (if A i a b then sample j else 0))) := by
  intro m
  obtain ⟨k,r,q,w,g,y⟩ := later i a b j m
  refine ⟨whenCheck k,fun l v => ?_⟩
  have d := v.trans_le r |>.trans (grows k)
  have e : 0 < whenCheck k := Nat.mul_pos (pos k) (by have := beyond k;omega)
  refine ⟨by omega,?_⟩
  rw [test_bit _ d,test_bit _ d]
  simp only [turn,probe,address,lit,dark,q,w,g,y,map_add,map_sub]
  abel

end
end Lens

#print axioms Lens.more
#print axioms Lens.forced
#print axioms Lens.question_shift
#print axioms Lens.digit_shift
