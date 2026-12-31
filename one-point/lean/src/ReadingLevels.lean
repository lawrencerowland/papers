import DialReady
/-! Every positive frame time lies at a unique level. All finite lists of positive times retain their levels upon highly divisible translation. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {r : ℕ → ℕ} {i j t n k m : ℕ} {W : Dates} {A : Bank}
variable {D E M : Shade} {F : ℕ → Shade}

def levelOf (r : ℕ → ℕ) (t : ℕ) :=
  if h : ∃ n, inBand (p ∘ r) n t then Classical.choose h else 0

theorem level_seen (h : largeSteps r) (a : 0 < t) :
    inBand (p ∘ r) (levelOf r t) t := by
  obtain ⟨n,_,v⟩ := allot_total (frame_chain h.2.1) a (by rw [comp_apply,h.1,p];exact one_dvd _)
  have d : ∃ n, inBand (p ∘ r) n t := ⟨n,v⟩
  rw [levelOf,dif_pos d]
  exact Classical.choose_spec d

theorem same_level (h : largeSteps r) (l : p (r m) ∣ t) (b : 0 < i) (e : i ≤ m) :
    levelOf r (t+i) = levelOf r i := by
  have v := level_seen h b
  have u := band_shift (frame_chain h.2.1) (n:=m) l b e
    (show i ∈ allot (p ∘ r) {levelOf r i} from ⟨_,mem_singleton _,v⟩)
  obtain ⟨j,s,w⟩ := u
  obtain rfl : j = levelOf r i := s
  have q := level_seen h (Nat.add_pos_right t b)
  exact le_antisymm (band_past (frame_chain h.2.1) w q.1) (band_past (frame_chain h.2.1) q w.1)

theorem use_level (h : largeSteps r) (F : ℕ → Shade) : stableAway (F ∘ levelOf r) := by
  exact fun m => ⟨_,pos (r m),fun _ l _ b e => congrArg F (same_level h l b e)⟩

theorem read_window (h : largeSteps r) (d : D ∩ E ⊆ M)
    (b : 0 < t) (c : nextBit^[5*t] (beginTape A) ∈ dialLamp r D E M) :
    nextBit^[5*t] (beginTape A) ∈ screened (dialRule D E M (levelOf r t)) := by
  have a : beginTape A ∈ alignedStarts := board_aligned (mem_range_self A)
  have l := level_seen h b
  have z : nextBit^[5*t] (beginTape A) ∈ layer r (levelOf r t) :=
    ⟨(window_bound _ _ _ _ c).1,(read_cut a _ _).mpr (mul_dvd_mul_left 5 l.1),
      fun g => l.2 (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) ((read_cut a _ _).mp g))⟩
  exact (layer_at h.2.1 d z).mp c

theorem cofinal_exists (a : positive W) (D E : Shade) (F : ℕ → Shade) :
    cofinalCopies W (fun t => F t = D) ∨ cofinalCopies W (fun t => F t = E) ∨
      cofinalCopies W (fun t => F t ≠ D ∧ F t ≠ E) := by
  by_cases m : cofinalCopies W (fun t => F t = D)
  · exact Or.inl m
  by_cases n : cofinalCopies W (fun t => F t = E)
  · exact Or.inr (Or.inl n)
  unfold cofinalCopies at m n
  push_neg at m n
  obtain ⟨e,p,k,u⟩ := m
  obtain ⟨f,q,l,v⟩ := n
  refine Or.inr (Or.inr (fun d b L => ?_))
  obtain ⟨t,w,g,y⟩ := (positive_power a (d*(e*f)) (Nat.mul_pos b (Nat.mul_pos p q)) (L+k+l)).late 1
  have r := dvd_trans (Nat.dvd_mul_left _ _) g
  exact ⟨t,w,dvd_trans (Nat.dvd_mul_right _ _) g,fun i h => y _ (by omega),
    u _ w (dvd_trans (Nat.dvd_mul_right _ _) r) (fun i h => y _ (by omega)),
    v _ w (dvd_trans (Nat.dvd_mul_left _ _) r) (fun i h => y _ (by omega))⟩

end
end Lens

#print axioms Lens.level_seen
#print axioms Lens.same_level
#print axioms Lens.use_level
#print axioms Lens.read_window
#print axioms Lens.cofinal_exists
