import ReadingLevels
/-! A limiting palette that accounts for every fixed number of digits of sufficiently late copies is readable. This uses one common set of dates at all precisions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {r : ℕ → ℕ} {i j t n k m : ℕ} {W : Dates} {A : Bank}
variable {D E M : Shade} {F : ℕ → Shade}

def approachedPalette (W : Dates) (F : ℕ → Shade) (M : Shade) :=
  ∀ n, cofinalCopies W (fun t => take n '' F t ⊆ take n '' M)

theorem limit_readable (a : positive W) (z : 0 ∈ W) (v : stableAway F)
    (b : approachedPalette W F M)
    (s : ∀ t ∈ W, 0 < t → nextBit^[5*t] (beginTape A) ∈ screened (F t)) :
    readable A W M := by
  intro n
  let G : ℕ → Shade := fun t => if take n '' F t ⊆ take n '' M then M else F t
  have l : stableAway G := by
    intro L
    obtain ⟨d,h,q⟩ := v L
    refine ⟨d,h,fun t p i g e => ?_⟩
    simp only [G,q t p i g e]
  have r : cofinalCopies W (fun t => G t = M) := by
    intro d p L
    obtain ⟨t,h,q,g,u⟩ := b n d p L
    exact ⟨t,h,q,g,if_pos u⟩
  refine ⟨_,⟨z,repeat_reading a l r n,fun t w p' => ?_⟩,by simp [initialReading]⟩
  have y := s t w p'
  refine ⟨(lit_from _ _).mp y.1,?_⟩
  rw [initialReading,if_neg p'.ne']
  by_cases q : p n ∣ t
  · rw [if_pos q,← grid_colour A q]
    have j : take n (screen (nextBit^[5*t] (beginTape A))) ∈ take n '' F t := mem_image_of_mem _ y.2
    dsimp only [G]
    split
    · next e => exact e j
    · exact j
  · rw [if_neg q]
    exact mem_univ _

theorem level_approach (h : largeSteps r)
    (b : cofinalCopies W (fun t => dialRule D E M (levelOf r t) ≠ D ∧
      dialRule D E M (levelOf r t) ≠ E)) :
    approachedPalette W (dialRule D E M ∘ levelOf r) M := by
  intro n d v L
  obtain ⟨t,a,j,q,u,w⟩ := b (d*p (r n)) (Nat.mul_pos v (pos _)) L
  have g := dvd_trans (Nat.dvd_mul_left _ _) j
  have k : n ≤ levelOf r t := band_past (frame_chain h.2.1) (level_seen h a) g
  refine ⟨t,a,dvd_trans (Nat.dvd_mul_right _ _) j,q,?_⟩
  have e : dialRule D E M (levelOf r t) = thirdRule D E M (levelOf r t) := by
    rw [dialRule]
    split
    · next s => exact (u (rule_left s _ _ _)).elim
    split
    · next s => exact (w (rule_right s _ _ _)).elim
    · rfl
  change take n '' dialRule D E M (levelOf r t) ⊆ take n '' M
  rw [e]
  exact (image_mono (inter_subset_right _ _)).trans (near_digits k M)

theorem one_of_three (h : largeSteps r) (a : positive W) (z : 0 ∈ W) (d : D ∩ E ⊆ M)
    (s : ∀ t ∈ W, 0 < t → nextBit^[5*t] (beginTape A) ∈ dialLamp r D E M) :
    readable A W D ∨ readable A W E ∨ readable A W M := by
  let F := dialRule D E M ∘ levelOf r
  have v : stableAway F := use_level h _
  have y : ∀ t ∈ W, 0 < t → nextBit^[5*t] (beginTape A) ∈ screened (F t) :=
    fun _ l p => read_window h d p (s _ l p)
  rcases cofinal_exists a D E F with u|u|u
  · exact Or.inl (side_readable a z v u y)
  · exact Or.inr (Or.inl (side_readable a z v u y))
  · exact Or.inr (Or.inr (limit_readable a z v (level_approach h u) y))

theorem dial_criterion (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (c : IsClosed M) (d : D ∩ E ⊆ M) (b : M ⊆ D ∪ E) {x : Tape} (q : dialReady x) :
    Diary nextBit x (dialLamp r D E M) ∈ central ↔
    Chorus.found nextBit x (screened D) ∨ Chorus.found nextBit x (screened E) ∨
      Chorus.found nextBit x (screened M) := by
  refine ⟨?_,three_sufficient g q a e b⟩
  obtain ⟨A,rfl,m⟩ := q.1.2
  intro h
  obtain ⟨Z,l,t,w⟩ := central_seed h
  have s : ∀ i ∈ {i : ℕ | 5*i ∈ Z}, 0 < i → nextBit^[5*i] (beginTape A) ∈ dialLamp r D E M :=
    fun _ u p => (w _ u (by omega)).2
  rcases one_of_three g (frame_positive l) t d s with f|f|f
  · exact Or.inl (m _ _ f a.1)
  · exact Or.inr (Or.inl (m _ _ f e.1))
  · exact Or.inr (Or.inr (m _ _ f c))

end
end Lens

#print axioms Lens.limit_readable
#print axioms Lens.level_approach
#print axioms Lens.one_of_three
#print axioms Lens.dial_criterion
