import CalmAnchor
/-! Changing the colour preserves a repeated bit when the two data slots have the same rank. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable [Layout] {k l i j a b r n m t : ℕ} {z g h : Hue} {s : Word} {A B : Bank}
variable {u v : Tag} {K U V : Set Tape} {x y : Tape} {P : Inside.Beta} {L : Set Inside.Beta}

theorem changed_ink (A : Bank) (s : Word) (z g h : Hue)
    (d : slot i ↔ slot j) (q : slot j → rank i = rank j)
    (a : decide (ink (copyOf A s z g) i = 1) = decide (ink (copyOf A s z g) j = 1)) :
    decide (ink (copyOf A s z h) i = 1) = decide (ink (copyOf A s z h) j = 1) := by
  by_cases w : slot j
  · have v : ∀ a b c d : Digit, decide (a+c = 1) = decide (b+c = 1) →
        decide (a+d = 1) = decide (b+d = 1) := by decide
    simp only [ink,if_pos w,if_pos (d.mpr w),q w,copyOf,turn,Pi.add_apply] at a ⊢
    exact v _ _ _ _ a
  · simp only [ink,if_neg w,if_neg (mt d.mp w)]

theorem translate_reading (A : Bank) (s : Word) (z g h : Hue)
    (d : p k ∣ r) (q : (t+i)/5 < p k) (u : (t+i)/5 = 0 → ¬slot r)
    (e : (nextBit^[5*r+t] (litTape A s z g)).val i = (nextBit^[t] (litTape A s z g)).val i) :
    (nextBit^[5*r+t] (litTape A s z h)).val i = (nextBit^[t] (litTape A s z h)).val i := by
  have b : slot (r+(t+i)/5) ↔ slot ((t+i)/5) := by
    rcases Nat.eq_zero_or_pos ((t+i)/5) with l|l
    · have a := u l
      rw [l,add_zero]
      exact iff_of_false a (fun w => (lt_irrefl _) w.1)
    exact slot_shift d l q
  have c : slot ((t+i)/5) → rank (r+(t+i)/5) = rank ((t+i)/5) :=
    fun h => rank_inside h.1 q d
  rw [nextBit,Orbit.evaluate,Orbit.evaluate] at e ⊢
  change stream (copyOf A s z g) (5*r+t+i) = stream (copyOf A s z g) (t+i) at e
  change stream (copyOf A s z h) (5*r+t+i) = stream (copyOf A s z h) (t+i)
  simp only [stream,flag,show (5*r+t+i)%5=(t+i)%5 by omega,
    show (5*r+t+i)/5=r+(t+i)/5 by omega] at e ⊢
  split
  · rename_i j
    rw [if_pos j,if_pos j] at e
    exact e
  · rename_i j
    rw [if_neg j,if_neg j] at e
    split
    · rename_i l
      rw [if_pos l,if_pos l] at e
      exact changed_ink A s z g h b c e
    · rfl

theorem uniform_return (b : tapeWorks A K) (a : x ∈ K)
    (e : P+P=P) (r : ∀ n, calmTimes n ∈ P)
    (l : travel nextBit P (beginTape A) = x) (d : litTape B s z z = x)
    (n : ℕ) :
    ∀ᶠ t : ℕ+ in P, ∀ g : Hue, ∀ i < n,
      (nextBit^[t.val] (litTape B s z g)).val i = (litTape B s z g).val i := by
  have j : travel nextBit P (litTape B s z z) = litTape B s z z := by
    rw [d,← l]
    exact congrFun (travel_idem continuous_next e) _
  have t := travel_at nextBit P (litTape B s z z)
  rw [j] at t
  have y := (continuous_subtype_val.tendsto _).comp t
  have q := y.eventually ((PiNat.isOpen_cylinder _ _ n).eventually_mem
    (PiNat.self_mem_cylinder (litTape B s z z).val n))
  filter_upwards [return_calm e r b (l.symm ▸ a) n,q] with t v p'
  obtain ⟨k,f,w,u,_⟩ := v
  intro g i h
  have f' : t.val = 5*k+0 := by omega
  rw [f']
  exact translate_reading B s z z g w (by have := grows n;omega) (fun _ => u)
    (by rw [←f'];exact p' i h)

end
end Lens

#print axioms Lens.changed_ink
#print axioms Lens.translate_reading
#print axioms Lens.uniform_return
