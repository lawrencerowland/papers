import LensAligned
/-! Equality to a prescribed precision is preserved by every shared mask and colour translation. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

def readAt (n : ℕ) (x : Frame) : Bool × Digit × Chips n :=
  (x.1,x.2.1,take n x.2.2)

theorem read_cont (n : ℕ) : Continuous (readAt n) :=
  continuous_fst.prod_mk (continuous_snd.fst.prod_mk ((take_cont _).comp continuous_snd.snd))

theorem read_turn (x : Frame) (d : Digit) (g : Hue) (n : ℕ) :
    readAt n (turn d g x) = (x.1,x.2.1+d,take n x.2.2 + take n g) := by
  simp [readAt,turn]

theorem preserve {x y : Frame} {b : Digit} (h : readAt n x = readAt n y)
    (q : take n f = take n g) : readAt n (turn b f x) = readAt n (turn b g y) := by
  rw [readAt,readAt,Prod.mk.injEq,Prod.mk.injEq] at h
  rw [read_turn,read_turn,h.1,h.2.1,h.2.2,q]

theorem alike (e : front k u = front k v) (i : ℕ) :
    readAt k (block k u i) = readAt k (block k v i) := by
  have w (l : ℕ) (h : l ≤ k) (t : ℕ) :
      readAt k (block l u t) = readAt k (block l v t) := by
    induction l generalizing t with
    | zero =>
      obtain ⟨a,_,_,q⟩ := initial_part e
      simp [block,readAt,a,q]
    | succ l ih =>
      rw [block,block]
      dsimp only
      let j := t/p l
      by_cases y : j=0
      · simp only [show t/p l = 0 from y,child,if_true]
        exact preserve (ih (by omega) _) rfl
      by_cases z : j=2
      · simp [show t/p l = 2 from z,child,check_at e h]
      by_cases q : j=3
      · simp only [show t/p l = 3 from q,child,show ¬(3:ℕ)=0 by decide,show ¬(3:ℕ)=1 by decide,
          show ¬(3:ℕ)=2 by decide,if_false,if_true]
        exact preserve rfl (request_at e h)
      simp only [child,show t/p l ≠ 0 from y,show t/p l ≠ 2 from z,
        show t/p l ≠ 3 from q,if_false,probe_at e h]
  exact w k le_rfl i

theorem low_view {x y : Frame} (e : readAt k x = readAt k y) (d : n ≤ k) :
    readAt n x = readAt n y := by
  simp only [readAt,Prod.mk.injEq] at e ⊢
  exact ⟨e.1,e.2.1,lower d e.2.2⟩

theorem alike_reel (e : front k u = front k v) (d : n ≤ k) (b : i < p k) :
    readAt n (reel u i) = readAt n (reel v i) := by
  rw [early u b,early v b]
  exact low_view (alike e i) d

end
end Lens

#print axioms Lens.read_cont
#print axioms Lens.read_turn
#print axioms Lens.preserve
#print axioms Lens.alike
#print axioms Lens.low_view
#print axioms Lens.alike_reel
