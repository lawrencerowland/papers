import LensFits
/-! Choose a fitting family of offsets of largest cardinality. A translated family occurring on arbitrarily long intervals cannot enlarge it. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : ℕ → Set (Chips n)}
variable {C : Finset (Chips n)} {d : Chips n}

def reproduce (R : ℕ → Set (Chips n)) (W : Dates) :=
  ∀ d : ℕ, 0 < d → ∀ L, Often (fun t => d ∣ t ∧ ∀ i < L, i ∈ W → t+i ∈ W ∧ R (t+i) ⊆ R i)

def supported (A : Bank) (R : ℕ → Set (Chips n)) (W : Dates) :=
  0 ∈ W ∧ reproduce R W ∧
    ∀ t ∈ W, 0 < t → clear (reel (dark A) t) ∧ take n (reel (dark A) t).2.2 ∈ R t

theorem support (e : yes A V) (n : ℕ) :
    ∃ W, supported A (fun _ => take n '' V) W := by
  obtain ⟨Y,_,_,_,T,c,m,x,U,o,b,j⟩ := e
  refine ⟨lights T x U,b,?_,?_⟩
  · intro d h L
    exact (from_system c m x o d h L).weaken fun t v => ⟨v.1,fun i p a => ⟨v.2 i p a,Subset.rfl⟩⟩
  intro t h p'
  obtain ⟨_,l,u⟩ := (entry _ _ _).mp (j _ p' h)
  exact ⟨l,mem_image_of_mem _ u⟩

def many (Q : ℕ → Prop) := ∀ m : ℕ, ∃ t : ℕ, ∀ i < m, Q (t+i)

theorem enough_room (h : supported A R W) (e : many (fun t => t ∈ W → accepts (R t) C (reel (dark A) t))) :
    arises A R W C := by
  intro k
  obtain ⟨l,b⟩ := h.2.1 (p k) (pos _) (p k)
  obtain ⟨t,g⟩ := e (l+p k)
  obtain ⟨a,p',u,d,y⟩ := b t
  refine ⟨a,d,fun i z v => ?_⟩
  have w := g (a+i-t) (by omega)
  rw [Nat.add_sub_of_le (show t ≤ a+i by omega)] at w
  have l := w (y i z v).1
  exact ⟨l.1,fun c h => (y i z v).2 (l.2 c h)⟩

theorem first_fit (h : supported A R W) : ∃ C, fits R W C := by
  have w : arises A R W {0} := by
    apply enough_room h
    intro m
    refine ⟨1,fun i _ v => ?_⟩
    obtain ⟨a,b⟩ := h.2.2 _ v (by omega)
    exact ⟨a,by simpa using b⟩
  obtain ⟨d,c⟩ := fit_limit w
  exact ⟨_,c⟩

def largest (R : ℕ → Set (Chips n)) (W : Dates) (C : Finset (Chips n)) :=
  ∀ D, fits R W D → D.card ≤ C.card

theorem most (h : supported A R W) :
    ∃ C, largest R W C ∧ ∃ u f, ∀ t ∈ W, compatible R u f C t := by
  let L := Finset.univ.filter (fits R W)
  obtain ⟨C,a⟩ := first_fit h
  have w : L.Nonempty := ⟨C,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
  obtain ⟨D,v,b⟩ := Finset.exists_max_image L Finset.card w
  exact ⟨D,fun F l => b F (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩),(Finset.mem_filter.mp v).2⟩

theorem mandatory (m : largest R W C) (e : arises A R W (insert 0 (moves d C))) :
    -d ∈ C := by
  obtain ⟨b,u⟩ := fit_limit e
  have h := m _ u
  rw [moves_size] at h
  by_contra a
  have l : 0 ∉ moves d C := by
    intro y
    obtain ⟨c,q,r⟩ := Finset.mem_image.mp y
    have p : c = -d := by rw [← zero_sub];exact eq_sub_of_add_eq (by rwa [add_comm])
    exact a (p ▸ q)
  rw [Finset.card_insert_of_not_mem l,moves_size] at h
  omega

theorem root (h : supported A R W) (e : ∀ t ∈ W, compatible R u f C t) :
    u.1 = true ∧ ∀ c ∈ C, take n u.2.2.2 + c ∈ R 0 := by
  have l := e 0 h.1
  rw [compatible,at_zero] at l
  exact ⟨l.1,l.2.2⟩

end
end Lens

#print axioms Lens.support
#print axioms Lens.enough_room
#print axioms Lens.first_fit
#print axioms Lens.most
#print axioms Lens.mandatory
#print axioms Lens.root
