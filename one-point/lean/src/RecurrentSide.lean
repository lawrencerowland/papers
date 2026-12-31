import SwitchBoundary
/-! In any two-way split of the positive dates some side gives copies of every finite pattern at arbitrarily divisible delays. A rule locally periodic off zero upgrades these to bounded gaps. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {W I : Dates} {D E : Shade} {F : ℕ → Shade} {s : ℕ → Prop} {i d L : ℕ}

def cofinalCopies (W : Dates) (s : ℕ → Prop) :=
  ∀ d, 0 < d → ∀ L, ∃ t, 0 < t ∧ d ∣ t ∧ matchAt W L t ∧ s t

def stableAway (F : ℕ → Shade) :=
  ∀ L, ∃ d : ℕ, 0 < d ∧ ∀ t, d ∣ t → ∀ i, 0 < i → i ≤ L → F (t+i) = F i

theorem one_side (a : positive W) (s : ℕ → Prop) :
    cofinalCopies W s ∨ cofinalCopies W (fun t => ¬s t) := by
  refine or_iff_not_imp_left.mpr (fun b => ?_)
  unfold cofinalCopies at b
  push_neg at b
  obtain ⟨e,p,k,w⟩ := b
  intro d q n
  obtain ⟨t,h,g,m⟩ := (positive_power a (e*d) (Nat.mul_pos p q) (k+n)).late 1
  have l := dvd_trans (Nat.dvd_mul_right _ _) g
  have r := dvd_trans (Nat.dvd_mul_left _ _) g
  exact ⟨t,h,r,fun i u => m _ (by omega),w _ h l (fun i u => m _ (by omega))⟩

theorem often_side (a : positive W) (v : stableAway F)
    (b : cofinalCopies W (fun t => F t = D)) (l : 0 < d) (L : ℕ) :
    Often (fun t => 0 < t ∧ d ∣ t ∧ matchAt W L t ∧ F t = D) := by
  obtain ⟨t,p,g,h,m⟩ := b d l L
  obtain ⟨e,q,y⟩ := v t
  obtain ⟨u,r⟩ := positive_power a (d*e) (Nat.mul_pos l q) (t+L)
  refine ⟨u+t,fun i => ?_⟩
  obtain ⟨j,z,k,s,w⟩ := r i
  have c := dvd_trans (Nat.dvd_mul_right _ _) s
  have f := dvd_trans (Nat.dvd_mul_left _ _) s
  refine ⟨j+t,by omega,by omega,by omega,dvd_add c g,?_,(y _ f t p le_rfl).trans m⟩
  intro i a b
  rw [Nat.add_assoc]
  exact w (t+i) (by omega) (h _ a b)

theorem frame_positive (a : positive W) : positive {i | 5*i ∈ W} := by
  intro L
  apply compressTime
  apply (positive_power a 5 (by decide) (5*L)).weaken
  rintro _ ⟨⟨t,rfl⟩,b⟩
  refine ⟨t,rfl,fun i h g => ?_⟩
  change 5*(t+i) ∈ W
  rw [Nat.mul_add]
  exact b _ (by omega) g

def bandColour (d : ℕ → ℕ) (I : Dates) (D E : Shade) (t : ℕ) :=
  if t ∈ allot d I then D else E

theorem band_stable {d : ℕ → ℕ} (h : chainLaw d) (e : d 0 = 1) (I : Dates) (D E : Shade) :
    stableAway (bandColour d I D E) := by
  refine fun L => ⟨d L,chain_pos h L,fun t p i a g => ?_⟩
  have k : t+i ∈ allot d I ↔ i ∈ allot d I := by
    refine ⟨fun u => ?_,band_shift h p a g⟩
    obtain ⟨n,_,q⟩ := allot_total h a (by rw [e];exact one_dvd _)
    by_contra v
    have m : n ∈ Iᶜ := fun b => v ⟨n,b,q⟩
    exact Set.disjoint_left.mp (allot_disjoint h disjoint_compl_right) u
      (band_shift h p a g ⟨n,m,q⟩)
  simp only [bandColour,k]

theorem band_choice {d : ℕ → ℕ} (a : positive W)
    (I : Dates) (D E : Shade) :
    ∃ V : Shade, (V = D ∨ V = E) ∧ cofinalCopies W (fun t => bandColour d I D E t = V) := by
  rcases one_side a (fun t => t ∈ allot d I) with v|v
  · refine ⟨D,Or.inl rfl,fun m p n => ?_⟩
    obtain ⟨t,l,w,g,h⟩ := v m p n
    exact ⟨t,l,w,g,if_pos h⟩
  · refine ⟨E,Or.inr rfl,fun m p n => ?_⟩
    obtain ⟨t,l,w,g,h⟩ := v m p n
    exact ⟨t,l,w,g,if_neg h⟩

end
end Lens

#print axioms Lens.one_side
#print axioms Lens.often_side
#print axioms Lens.frame_positive
#print axioms Lens.band_stable
#print axioms Lens.band_choice
