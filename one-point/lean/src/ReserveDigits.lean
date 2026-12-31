import UniqueAppointment
/-! On any section at any given date the unused odd colour digits can pay for the entire appointment. The even branch addresses remain free. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {x y : Tape} {t n k i j a b q : ℕ} {B : Bank} {s : Word} {z g w : Hue}

def watchSlot (i : ℕ) := 5 ≤ i ∧ i % 2 = 1

def fillWatch (f g : ℕ → ℕ → Digit) : Hue := fun i =>
  let v := ((i-5)/4).unpair
  if i%4=1 then f v.1 v.2 else g v.1 v.2

theorem fill_first (f g : ℕ → ℕ → Digit) (t b : ℕ) :
    fillWatch f g (watchIndex t b) = f t b := by
  dsimp [fillWatch,watchIndex]
  rw [show (4 * t.pair b + 5 - 5)/4 = t.pair b by omega,Nat.unpair_pair,
    if_pos (by omega)]

theorem fill_later (f g : ℕ → ℕ → Digit) (t b : ℕ) :
    fillWatch f g (watchIndex t b+2) = g t b := by
  dsimp [fillWatch,watchIndex]
  rw [show (4 * t.pair b + 5 + 2 - 5)/4 = t.pair b by omega,Nat.unpair_pair,
    if_neg (by omega)]

theorem reserve_appointment (key₀ : Word) (B : Bank) (s : Word) (z : Hue) (t : ℕ) :
    ∃ f : Hue, ∀ g : Hue, (∀ i, watchSlot i → g i = f i) →
      nextBit^[t] (litTape B s z g) ∈ appointment key₀ := by
  let y := nextBit^[t] (litTape B s z z)
  let a := fun n b => watchValue key₀ y n b
  let p := fun n b => a n b - phaseScreen y (watchIndex n b) + z (watchIndex n b)
  let q := fun n b => a n b - phaseScreen (nextBit^[n] y) (watchIndex n b+2) + z (watchIndex n b+2)
  refine ⟨fillWatch p q,fun g h n b => ?_⟩
  have u : watchValue key₀ (nextBit^[t] (litTape B s z g)) n b = a n b := by
    dsimp [a,y,watchValue]
    rw [aligned_wait (lit_aligned B s z g) (lit_aligned B s z z)]
  rw [u]
  constructor
  · rw [phase_translate B s z g t,Pi.add_apply,Pi.sub_apply,
      h _ (by unfold watchSlot watchIndex;omega),fill_first]
    change phaseScreen y _ + (a n b - phaseScreen y _ + z _ - z _) = _
    rw [add_sub_cancel_right,add_comm,sub_add_cancel]
  rw [←iterate_add_apply,phase_translate B s z g (n+t),Pi.add_apply,Pi.sub_apply,
    h _ (by unfold watchSlot watchIndex;omega),fill_later,iterate_add_apply]
  change phaseScreen (nextBit^[n] y) _ +
      (a n b - phaseScreen (nextBit^[n] y) _ + z _ - z _) = _
  rw [add_sub_cancel_right,add_comm,sub_add_cancel]
end
end Lens

#print axioms Lens.fill_first
#print axioms Lens.fill_later
#print axioms Lens.reserve_appointment
