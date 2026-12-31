import LensWords
/-! Away from zero exactly one instruction can change. Every instruction occupies a whole block, and its rank mask is read at the absolute rank. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

theorem neutral (u : Tag) (h : i < p k) : reel u (p k*1+i) = reel stock i := by
  rw [at_slot u (show 1 ≤ last k by have := beyond k;omega) h]
  simp [child,plain]

theorem audit (u : Tag) (h : i < p k) :
    reel u (p k*2+i) = turn (check u k (rank (p k*2+i))) 0 (reel stock i) := by
  have d : 2 ≤ last k := by have := beyond k;omega
  rw [at_slot u d h,slot_rank (by omega) d h]
  simp [child]

theorem signal (u : Tag) (h : i < p k) :
    reel u (p k*3+i) = turn 0 (request u k) (reel stock i) := by
  rw [at_slot u (show 3 ≤ last k by have := beyond k;omega) h]
  simp [child]

theorem test_bit (u : Tag) (h : i < p k) :
    reel u (whenCheck k+i) = turn 0 (probe u k) (reel stock i) := by
  rw [whenCheck,at_slot u le_rfl h,child]
  have := beyond k
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  rfl

theorem date (e : p m ≤ t) :
    ∃ k ≥ m, p k ≤ t ∧ t < p (k+1) ∧ ∃ d : Frame, (∀ u, reel u t = d) ∨
      (∀ u, reel u t = turn (check u k (rank t)) 0 d) ∨
      (∀ u, reel u t = turn 0 (request u k) d) ∨
      ((∃ i < p k, t = whenCheck k+i) ∧ ∀ u, reel u t = turn 0 (probe u k) d) := by
  obtain ⟨k,a,b⟩ := bracket ((pos _).trans_le e)
  have v : m ≤ k := le_of_not_gt fun w => (b.trans_le (expands.monotone w)).not_le e
  have j : 0 < t/p k := Nat.div_pos a (pos _)
  have r : t/p k ≤ last k := by
    rw [period,Nat.mul_comm] at b
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pos k)).mpr b)
  let i := t%p k
  have h : i < p k := Nat.mod_lt _ (pos k)
  have l : t = p k*(t/p k)+i := (Nat.div_add_mod _ _).symm
  refine ⟨k,v,a,b,?_⟩
  by_cases c : t/p k = 2
  · rw [c] at l
    exact ⟨reel stock i,Or.inr (Or.inl fun u => by rw [l,audit u h])⟩
  by_cases f : t/p k = 3
  · rw [f] at l
    exact ⟨reel stock i,Or.inr (Or.inr (Or.inl fun u => by rw [l,signal u h]))⟩
  by_cases z : t/p k = last k
  · rw [z] at l
    exact ⟨reel stock i,Or.inr (Or.inr (Or.inr ⟨⟨i,h,l⟩,fun u =>
      by rw [show t = whenCheck k+i from l,test_bit u h]⟩))⟩
  refine ⟨reel stock t,Or.inl (fun u => ?_)⟩
  rw [l,at_slot u r h,at_slot stock r h]
  simp [child,j.ne',c,f,z]

theorem same_lamp (A B : Bank) (p' : 0 < t) :
    clear (reel (dark A) t) ↔ clear (reel (dark B) t) := by
  obtain ⟨k,_,_,_,d,h|h|h|⟨_,h⟩⟩ := date (m:=0) p'
  · rw [h,h]
  · rw [h,h,check_dark,check_dark]
  · simp only [h,clear,turn]
  · simp only [h,clear,turn]

end
end Lens

#print axioms Lens.neutral
#print axioms Lens.audit
#print axioms Lens.signal
#print axioms Lens.test_bit
#print axioms Lens.date
#print axioms Lens.same_lamp
