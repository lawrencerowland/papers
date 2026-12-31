import DistinctDials
/-! Long runs with a fixed relative translation force individual marks in any subset of a single section that carries the start. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}
variable {d : Chips n}

theorem colour_copy (B : Bank) (s : Word) (z g : Hue) (h : p n ∣ t) :
    take n (screen (nextBit^[5*t] (litTape B s z g))) =
      take n ((reel (lit B s z) t).2.2 + (g-z)) := by
  funext i
  exact read_colour (x:=litTape B s z g) (α:=copyOf B s z g) rfl
    (dvd_trans (divides (show i.val+1 ≤ n from i.isLt)) h)

theorem matches_shift (w : Chorus.carries nextBit (beginTape A) K)
    (q : shiftSeen A (lit B s z) d) :
    ∃ t, p n ∣ t ∧ take n (reel (lit B s z) t).2.2 =
      take n (reel (dark A) t).2.2 + d ∧
      take n (reel (dark A) t).2.2 ∈ take n '' (screen '' K) ∧
      ∀ y ∈ K, take n (screen (nextBit^[5*t] y)) ∈ take n '' (screen '' K) := by
  let R := take n '' (screen '' K)
  let O := (take n ∘ screen) ⁻¹' R
  have u : K ⊆ O := fun y b => mem_image_of_mem _ (mem_image_of_mem _ b)
  have o : IsOpen O := (isOpen_discrete _).preimage ((take_cont _).comp screen_cont)
  have h : Often (fun t => p n ∣ t ∧ 5*t ∈ Chorus.move nextBit (beginTape A) K O) := by
    apply compressTime
    apply (Chorus.multiples continuous_next w o u (Nat.mul_pos (by decide : 0 < 5) (pos n))).weaken
    rintro _ ⟨⟨r,rfl⟩,b⟩
    exact ⟨p n*r,mul_assoc _ _ _,dvd_mul_right _ _,by rwa [←mul_assoc]⟩
  obtain ⟨l,f⟩ := h
  obtain ⟨a,v⟩ := q (l+1)
  obtain ⟨t,b,c,h₁,h₂⟩ := f a
  have e := (v (t-a) (by omega)).2
  rw [Nat.add_sub_of_le b] at e
  refine ⟨t,h₁,e,?_,h₂.2.2⟩
  rw [← grid_colour A h₁]
  exact h₂.2.1

theorem subtract_shift {M : Set (Chips n)} {a b : Chips n} (l : a ∈ M)
    (e : ∀ y ∈ M, b+y ∈ M) : a-b ∈ M := by
  let f : M → M := fun y => ⟨b+y.1,e y.1 y.2⟩
  have inj : Injective f := fun y z u => Subtype.ext (add_left_cancel (congrArg Subtype.val u))
  obtain ⟨y,h⟩ := Finite.surjective_of_injective inj ⟨a,l⟩
  have v : b+y.val = a := congrArg Subtype.val h
  rw [←v,add_sub_cancel_left]
  exact y.property

theorem section_forces (w : Chorus.carries nextBit (beginTape A) K)
    (a : K ⊆ range (litTape B s z)) (q : shiftSeen A (lit B s z) d) :
    take n z - d ∈ take n '' (screen '' K) := by
  obtain ⟨t,r,e,p,h⟩ := matches_shift w q
  let u := take n (reel (dark A) t).2.2
  change take n (reel (lit B s z) t).2.2 = u + d at e
  rw [show take n z - d = u - (u + d - take n z) by abel]
  apply subtract_shift p
  rintro _ ⟨_,⟨y,b,rfl⟩,rfl⟩
  obtain ⟨g,rfl⟩ := a b
  have l := h _ b
  rw [colour_copy _ _ _ _ r,map_add,e,map_sub] at l
  rw [own_screen,show u + d - take n z + take n g = u + d + (take n g - take n z) by abel]
  exact l

theorem mark_required (w : Chorus.carries nextBit (beginTape A) K)
    (a : K ⊆ range (litTape B s z))
    (q : ∀ n, shiftSeen A (lit B s z) (take n (z-g))) : litTape B s z g ∈ K := by
  have v : g ∈ screen '' K := by
    apply all_digits (w.1.isCompact.image screen_cont).isClosed
    intro n
    have b := section_forces w a (q n)
    rwa [map_sub,sub_sub_cancel] at b
  obtain ⟨y,b,rfl⟩ := v
  obtain ⟨u,rfl⟩ := a b
  rwa [own_screen]
end
end Lens

#print axioms Lens.colour_copy
#print axioms Lens.matches_shift
#print axioms Lens.subtract_shift
#print axioms Lens.section_forces
#print axioms Lens.mark_required
