import LongTiles
/-! Use two tests in successive intervals. One whole test fits inside a single tile, even for a limit of shifts that has lost the original alignment. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {w : Word} {m n i j k d t : ℕ} {x y : Orbit.Phase w}
variable {F : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}
variable {L R : Set Inside.Beta} {p : Inside.Beta}

theorem tile_bound (t : boundedTiles w d) (a : (↑F : Set _) ⊆ phasePowers x)
    (s : survives (↑F : Set (Orbit.Phase w))) : F.card ≤ d := by
  obtain ⟨n,_,e⟩ := distinguish_tail s 0
  obtain ⟨k,z,l⟩ := distinguish_tail s n
  obtain ⟨m,q,v,h⟩ := t k
  obtain ⟨r,b,p,u⟩ := aligned_sample a (Nat.zero_lt_of_lt q) k
  have g : ∃ c : F → Fin d, Injective c := by
    by_cases j : r+n ≤ m
    · choose c f using fun y : F => h (p y)
      refine ⟨c,fun x y w' => e x y ?_⟩
      intro i _ a'
      rw [u x i (by omega),u y i (by omega),Nat.add_assoc,Nat.add_assoc (m*p y),
        f x _ (by omega),f y _ (by omega),w']
    choose c f using fun y : F => h (p y+1)
    refine ⟨c,fun x y w' => l x y ?_⟩
    intro i j' v'
    have y' (s : F) : m*p s+r+i=m*(p s+1)+(r+i-m) := by
      rw [Nat.mul_add,Nat.mul_one];omega
    rw [u x i v',u y i v',y' x,y' y,f x _ (by omega),f y _ (by omega),w']
  obtain ⟨c,j⟩ := g
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective c j

theorem tile_finite (t : boundedTiles w d) (a : K ⊆ phasePowers x) (s : survives K) :
    K.Finite := by
  by_contra y
  obtain ⟨F,u,l⟩ := Set.Infinite.exists_subset_card_eq y (d+1)
  have z := tile_bound t (u.trans a) (fun n => (s n).mono u)
  omega

theorem distal_finite (t : boundedTiles w d) (a : K ⊆ phasePowers x)
    (s : separateOn Orbit.step K) : K.Finite :=
  tile_finite t a (fun n => s _ (time_in _ n))

theorem tile_position (h : irredundant Orbit.step x K) : K ⊆ phasePowers x := by
  intro y a m l
  have b := prune (Orbit.cont w) h.1 (power_closed _ _ m) (power_start _ _ _) l
    (fun _ e => power_shift (Orbit.cont w) e)
  exact ((h.2 _ (inter_subset_left _ _) b).symm.subset a).2

theorem finite_irredundant (t : boundedTiles w d) (h : irredundant Orbit.step x K) :
    K.Finite := by
  by_contra g
  obtain ⟨J,s,a,u⟩ := many_distal (Orbit.cont w) h g
  exact a (distal_finite t (s.trans (tile_position h)) u)
end
end Lens

#print axioms Lens.tile_bound
#print axioms Lens.tile_finite
#print axioms Lens.distal_finite
#print axioms Lens.tile_position
#print axioms Lens.finite_irredundant
