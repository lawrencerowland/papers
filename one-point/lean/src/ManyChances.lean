import DisjointFailures
/-! Infinitely many syndetic schedules. Any one participant can fail on at most one schedule, even if schedules are sampled on different days. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}
variable {U V : Set RowState} {r l a₀ : ℕ}

def chances {X : Type} (T : X → X) (x : X) (K V : Set X) (D : ℕ → Dates) :=
  (∀ i, Often (fun t => t ∈ D i)) ∧
  (∀ i, ∀ t ∈ D i, 0 < t ∧ T^[t] x ∈ V) ∧
  ∀ y ∈ K, ∀ i j, ∀ s ∈ D i, ∀ t ∈ D j, T^[s] y ∉ V → T^[t] y ∉ V → i = j

theorem studs_inj : Injective studs := by
  intro i j e
  exact dot_inj (congrArg (fun x : Dressed => x.1.2.1) (rowInit_inj e))

theorem many_chances (u : K ⊆ rowSet) (c : Chorus.carries rowStep baseRow K)
    (o : IsOpen V) (w : K ∩ lightCutᶜ ⊆ V) :
    ∃ D : ℕ → Dates, chances rowStep baseRow K V D := by
  choose f l v using range_of_misses u c o w
  let r : ℕ → ℕ := fun i => f^[i] 0
  have a : ∀ i, f (r i) = r (i+1) := fun i => (iterate_succ_apply' f i 0).symm
  have b : Monotone r := monotone_nat_of_le_succ fun i => (l _).trans_eq (a i)
  let D (i) := {t | boundedMiss K V (r i) (f (r i)) t}
  refine ⟨D,fun i => v _,fun _ _ h => ⟨h.1,h.2.1⟩,
    fun y h i j s p t q e d => ?_⟩
  obtain ⟨k,g,m,x⟩ := p.2.2 _ h e
  obtain ⟨k',g',m',x'⟩ := q.2.2 _ h d
  obtain rfl := studs_inj (x.symm.trans x')
  rw [a] at m m'
  rcases lt_trichotomy i j with u|u|u
  · exact ((not_le.mpr m) ((b u).trans g')).elim
  · exact u
  · exact ((not_le.mpr m') ((b u).trans g)).elim

theorem all_sizes {X : Type} {T : X → X} {x : X} {L Z : Set X} {D : ℕ → Dates}
    (h : chances T x L Z D) (k : ℕ) :
    ∃ b, ∀ n, ∃ t : Fin (k+1) → ℕ, (∀ i, n ≤ t i ∧ t i ≤ n+b ∧ 0 < t i ∧ T^[t i] x ∈ Z) ∧
      ∀ F : Finset X, F.card ≤ k → (F : Set X) ⊆ L → ∃ i, MapsTo (T^[t i]) (F : Set X) Z := by
  choose d r using h.1
  obtain ⟨b,e⟩ := (finite_range (fun i : Fin (k+1) => d i.val)).bddAbove
  refine ⟨b,fun n => ?_⟩
  choose t a v u using fun i : Fin (k+1) => r i.val n
  have w : ∀ i : Fin (k+1), d i.val ≤ b := fun i =>
    e ⟨i,rfl⟩
  refine ⟨t,fun i => ⟨a i,(v i).trans (Nat.add_le_add_left (w i) _),h.2.1 _ _ (u i)⟩,
    fun F f s => ?_⟩
  by_contra g
  have q : ∀ i, ∃ y ∈ F, T^[t i] y ∉ Z := by
    intro i
    by_contra! y
    exact g ⟨i,fun x h => y x h⟩
  choose z p m using q
  have c : F.card < (Finset.univ : Finset (Fin (k+1))).card := by simp;omega
  obtain ⟨i,_,j,_,a,r⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to c
    (f:=z) (fun i _ => p i)
  exact a (Fin.ext (h.2.2 _ (s (p i)) _ _ _ (u i) _ (u j) (m i) (by rw [r];exact m j)))
end
end Lens

#print axioms Lens.studs_inj
#print axioms Lens.many_chances
#print axioms Lens.all_sizes
