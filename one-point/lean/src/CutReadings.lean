import TapeOrigin
/-! At the start of any ordinary nonzero child its lamp is determined by the lamp at the last child. This relation persists on the whole power component. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}

def litChild (k j : ℕ) (r : Digit) :=
  (child k stock j).1.1 = true ∧ (child k stock j).2.1 k + r = 0

theorem fixed_child (u : Tag) (l : 0 < j) (e : j ≠ 2) :
    (child k u j).1 = (child k stock j).1 ∧
    (child k u j).2.1 = (child k stock j).2.1 := by
  simp only [child,if_neg l.ne',if_neg e]
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  split <;> exact ⟨rfl,rfl⟩

theorem child_rule {u v : Tag} {f g : Hue} (d : aligned (reel u) a (k+1) v f g)
    (l : 0 < j) (e : j ≠ 2) (r : j ≤ last k) :
    clear (reel u (a+p k*j)) ↔ litChild k j (f k) := by
  have q := within _ d r (pos _)
  have b : ∀ w : Tag, block k w 0 = (w.1,0,w.2.2.2) := fun w => by
    rw [← early w (pos _),at_zero]
  simp only [Nat.add_zero,framed,b,turn,place,if_pos rfl,if_true,Pi.add_apply,zero_add,submask,l.ne',
    false_and,if_false,clear] at q
  rw [q]
  simp only [litChild,clear,(fixed_child (k:=k) v l e).1,(fixed_child (k:=k) v l e).2]

theorem last_rule (k : ℕ) (r : Digit) : litChild k (last k) r ↔ r = 0 := by
  have := beyond k
  rw [litChild,child,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  simp [stock,lit]

theorem paired_reading (h : x ∈ cut (k+1)) (l : 0 < j) (e : j ≠ 2) (r : j ≤ last k) :
    ∃ f : Digit, (nextBit^[clockSize k*j] x ∈ torch ↔ litChild k j f) ∧
      (nextBit^[clockSize k*last k] x ∈ torch ↔ f = 0) := by
  let J := clockSize k*j
  let H := clockSize k*last k
  let F := fun z : Tape => (bulb (nextBit^[J] z),bulb (nextBit^[H] z))
  have c : Continuous F := (bulb_cont.comp (continuous_next.iterate _)).prod_mk
    (bulb_cont.comp (continuous_next.iterate _))
  obtain ⟨_,b,t,d,rfl⟩ := mem_closure_iff.mp h _ ((isOpen_discrete {F x}).preimage c)
    (show x ∈ F ⁻¹' {F x} from mem_singleton _)
  have w (i : ℕ) (q : bulb (nextBit^[i] (nextBit^[t] origin)) = bulb (nextBit^[i] x)) :
      nextBit^[i] x ∈ torch ↔ nextBit^[i] (nextBit^[t] origin) ∈ torch := by
    rw [←bulb_on,←bulb_on,q]
  change F (nextBit^[t] origin) = F x at b
  rw [w J (congrArg Prod.fst b),w H (congrArg Prod.snd b)]
  obtain ⟨a,rfl⟩ := d
  obtain ⟨v,f,g,m⟩ := grid (dark allGraph) (Nat.dvd_mul_right (p (k+1)) a)
  have z (i : ℕ) :
      nextBit^[clockSize k*i] (nextBit^[clockSize (k+1)*a] origin) ∈ torch ↔
        clear (reel (dark allGraph) (p (k+1)*a+p k*i)) := by
    rw [← iterate_add_apply,Nat.add_comm,clockSize,clockSize,Nat.mul_assoc,Nat.mul_assoc,
      ← Nat.mul_add,origin,lit_from]
  have s := beyond k
  exact ⟨f k,(z _).trans (child_rule m l e r),
    (z _).trans ((child_rule m (by omega) (by omega) le_rfl).trans (last_rule _ _))⟩

theorem rigid_children (b : x ∈ cut (k+1)) (d : y ∈ cut (k+1))
    (l : 0 < j) (e : j ≠ 2) (r : j ≤ last k)
    (a : nextBit^[clockSize k*last k] x ∈ torch ↔ nextBit^[clockSize k*last k] y ∈ torch) :
    nextBit^[clockSize k*j] x ∈ torch ↔ nextBit^[clockSize k*j] y ∈ torch := by
  obtain ⟨f,g,q⟩ := paired_reading b l e r
  obtain ⟨u,v,w⟩ := paired_reading d l e r
  have h : f = 0 ↔ u = 0 := q.symm.trans (a.trans w)
  have m : f = u := (by decide : ∀ a b : Digit, (a = 0 ↔ b = 0) → a = b) f u h
  rw [g,v,m]

end
end Lens

#print axioms Lens.fixed_child
#print axioms Lens.child_rule
#print axioms Lens.last_rule
#print axioms Lens.paired_reading
#print axioms Lens.rigid_children
