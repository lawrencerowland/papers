import CommonTape
/-! In a second minimal binary shift, points which eventually agree with the chosen point at the same times form a dense set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Blue.Signal
variable {F G : Set Block} {x y z : Block} {i j k g a m n : ℕ}

theorem persist_splice (h : x ∈ stockpile n) (e : x.n = (primary n).n+m) (k : ℕ) :
    ∃ y ∈ stockpile (n+k), y.n = (primary (n+k)).n + m ∧ spliced m x = spliced m y := by
  induction k with
  | zero => exact ⟨_,h,e,rfl⟩
  | succ k ih =>
    obtain ⟨y,v,a,g⟩ := ih
    refine ⟨_,extend_word v 0 (by decide),?_,g.trans (same_splice a)⟩
    rw [Nat.add_succ n,primary_next]
    simp only [Signal.join]
    omega

theorem in_common (h : x ∈ stockpile n) (e : x.n = (primary n).n+m) :
    spliced m x ∈ Orbit.sub commonTape := by
  intro k
  obtain ⟨y,v,a,g⟩ := persist_splice h e k
  obtain ⟨t,w⟩ := inside_tape v
  have := primary_long (n+k)
  rw [g]
  refine ⟨t,fun i j => ?_⟩
  have u : i < y.n := by omega
  rw [w i u,spliced,if_pos u]

abbrev Joined := Orbit.Phase commonTape
abbrev advanceJoined := @Orbit.step commonTape
def joinedStart := Orbit.start commonTape

theorem join_at (d k : ℕ) : ∃ y : Joined,
    (∀ i < k, y.val i = commonTape (d+i)) ∧
    ∃ t : ℕ, advanceJoined^[t] y = advanceJoined^[t] joinedStart := by
  obtain ⟨x,h,s,e⟩ := add_spaces (d+k) d
  let z : Joined := ⟨_,in_common h e⟩
  have b := s.fits
  have r := primary_long (d+k)
  refine ⟨advanceJoined^[d] z,?_,x.n,?_⟩
  · intro i a
    rw [Orbit.evaluate]
    change spliced d x (d+i) = _
    have p := s.read (d+i) (by omega)
    rw [Nat.zero_add] at p
    rw [spliced,if_pos (by omega),p,primary_read (n:=d+k) (by omega)]
  · apply Subtype.ext
    funext i
    rw [Orbit.evaluate,Orbit.evaluate,Orbit.evaluate]
    change spliced d x (d+(x.n+i)) = commonTape (x.n+i)
    rw [spliced,if_neg (by omega),Nat.add_sub_cancel_left]

theorem dense_tails : Dense {y : Joined | ∃ t : ℕ,
    advanceJoined^[t] y = advanceJoined^[t] joinedStart} := by
  apply dense_iff_inter_open.mpr
  rintro U o ⟨x,g⟩
  obtain ⟨k,p⟩ := Orbit.neighbourhood o g
  obtain ⟨d,a⟩ := x.property k
  obtain ⟨y,b,r⟩ := join_at d k
  exact ⟨_,p y (fun i h => (b i h).trans (a i h).symm),r⟩
end
end Lens

#print axioms Lens.persist_splice
#print axioms Lens.in_common
#print axioms Lens.join_at
#print axioms Lens.dense_tails
