import OccupiedSlot
import FromGrid
import WordTraces
/-! Near returns can be found in arbitrarily long runs of a prescribed comparison. One grid label works for the entire set of marks. -/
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
variable {c d e : Hue × Hue} {O : Set Tape}
variable {R : Tag → Hue → Prop}

def sharedRuns (A : Bank) (R : Tag → Hue → Prop) :=
  ∀ n, many (fun t => ∀ u h, R u h → readAt n (reel u t) =
    readAt n (turn 0 h (reel (dark A) t)))

theorem in_a_run (b : tapeWorks A K) (a : sharedRuns A R) (n : ℕ) :
    ∃ t, p n ∣ t ∧ ¬slot t ∧
      (∀ i < n, ∀ u h, R u h → readAt n (reel u (t+i)) =
        readAt n (turn 0 h (reel (dark A) (t+i)))) ∧
      5*t ∈ Chorus.move nextBit (beginTape A) K (torch ∩ Subtype.val ⁻¹' traces K n) := by
  obtain ⟨j,V,o,l,r,f⟩ := free_gate b
  let D := V ∩ (Subtype.val ⁻¹' traces K n)
  have d : IsOpen D := o.inter ((traces_open _ _).preimage continuous_subtype_val)
  have e : K ⊆ D := fun y h => ⟨l h,traces_of h n⟩
  let m := j+n
  have w : Often (fun t => p m ∣ t ∧ 5*t ∈ Chorus.move nextBit (beginTape A) K D) := by
    apply compressTime
    apply (Chorus.multiples continuous_next b.2 d e (Nat.mul_pos (by decide : 0 < 5) (pos m))).weaken
    rintro _ ⟨⟨i,rfl⟩,b⟩
    exact ⟨p m*i,mul_assoc _ _ _,dvd_mul_right _ _,by rwa [←mul_assoc]⟩
  obtain ⟨z,p'⟩ := w
  obtain ⟨j',y⟩ := a n (z+n)
  obtain ⟨t,b',c',s,h,u,v⟩ := p' j'
  refine ⟨t,dvd_trans (divides (Nat.le_add_left n j)) s,
    f _ (dvd_trans (divides (Nat.le_add_right j n)) s) u.1,
    fun i q => ?_,h,⟨r u.1,u.2⟩,fun x e => ⟨r (v x e).1,(v x e).2⟩⟩
  have d' := y (t+i-j') (by omega)
  rwa [Nat.add_sub_of_le (by omega : j' ≤ t+i)] at d'

theorem transferred_view (b : tapeWorks A K) (a : sharedRuns A R) (n : ℕ) :
    ∃ (v : Tag) (d : Hue × Hue), stream (dress v d) ∈ traces K n ∧
      ∀ u h, R u h → ∀ c, present K u c → stream (dress v (d+c+(0,h))) ∈ traces K n := by
  obtain ⟨t,r,l,e,_,x,y⟩ := in_a_run b a n
  obtain ⟨v,f,g,w⟩ := grid (dark A) r
  have d := (lit_from _ _).mp x.1
  refine ⟨v,(f,g),traces_take x.2 ?_,fun u h q c p' => ?_⟩
  · intro i h
    symm
    rw [nextBit,Orbit.evaluate]
    change stream (reel (dark A)) (5*t+i) = _
    rw [stream_shift _ r l h]
    refine stream_fit (fun j s => ?_) h
    rw [shift,dressed_grid w d s]
  · obtain ⟨z,u',g'⟩ := p'
    have lp := (lit_now g' t).mp (y z u').1
    refine traces_take (y z u').2 (fun i j => ?_)
    symm
    rw [nextBit,Orbit.evaluate,g',stream_shift _ r l j]
    exact stream_fit (dressed_transfer r w d lp (fun i k => e i k _ _ q)) j
end
end Lens

#print axioms Lens.in_a_run
#print axioms Lens.transferred_view
