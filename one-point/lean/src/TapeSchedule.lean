import TapeMoves
import OneBranch
/-! A competing carrier on the tape supplies a single compatible schedule. At precision n impose colour restrictions only at multiples of p n. Retain the lamp restrictions throughout. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}
variable {K : Set Tape} {D : Shade} {O : Set Tape}

def tapeWorks (A : Bank) (K : Set Tape) :=
  K ⊆ torch ∧ Chorus.carries nextBit (beginTape A) K

def tapeTimes (A : Bank) (K : Set Tape) :=
  insert 0 {t | 5*t ∈ Chorus.move nextBit (beginTape A) K torch}

def snapshot (A : Bank) (K : Set Tape) (n t : ℕ) :=
  if p n ∣ t then take n '' (screen '' (nextBit^[5*t] '' (K ∪ {x | x = beginTape A ∧ 0 < t})))
  else univ

theorem tape_zero (A : Bank) (K : Set Tape) (n : ℕ) :
    snapshot A K n 0 = take n '' (screen '' K) := by simp [snapshot]

theorem may_read {y : Tape} (h : y ∈ K ∨ y = beginTape A ∧ 0 < t) :
    take n (screen (nextBit^[5*t] y)) ∈ snapshot A K n t := by
  rw [snapshot]
  split
  · exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ h))
  · exact mem_univ _

theorem compressTime {Q : ℕ → Prop} (w : Often fun t => ∃ a, t = 5*a ∧ Q a) : Often Q := by
  obtain ⟨h,e⟩ := w
  refine ⟨h,fun n => ?_⟩
  obtain ⟨_,b,r,a,rfl,c⟩ := e (5*n)
  exact ⟨a,by omega,by omega,c⟩

theorem read_tape (w : tapeWorks A K) :
    readable A (tapeTimes A K) (screen '' K) := by
  intro n
  refine ⟨_,⟨mem_insert _ _,?_,?_⟩,tape_zero A K n⟩
  · intro d h L
    let I := (Finset.range L).filter (fun t => t ∈ tapeTimes A K)
    let U := fun i => torch ∩ (take n ∘ screen) ⁻¹' (snapshot A K n i)
    have o (i) : IsOpen (U i) :=
      torch_clopen.2.inter ((isOpen_discrete _).preimage ((take_cont _).comp screen_cont))
    let V := torch ∩ ⋂ i ∈ I, nextBit^[5*i] ⁻¹' U i
    have l : IsOpen V := torch_clopen.2.inter
      (isOpen_biInter_finset fun i _ => (o i).preimage (continuous_next.iterate (5*i)))
    have b : K ⊆ V := by
      intro y q
      refine ⟨w.1 q,mem_iInter₂.mpr fun i a => ⟨?_,may_read (Or.inl q)⟩⟩
      rcases (Finset.mem_filter.mp a).2 with rfl|u
      · exact w.1 q
      · exact u.2.2 y q
    apply compressTime
    have j' : 0 < 5*(p n*d) := Nat.mul_pos (by decide) (Nat.mul_pos (pos _) h)
    apply (Chorus.multiples continuous_next w.2 l b j').weaken
    rintro t ⟨⟨k,rfl⟩,p',q,r⟩
    rw [Nat.mul_assoc 5] at p' q r ⊢
    have y : p n ∣ (p n*d*k) := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
    have z : d ∣ (p n*d*k) := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
    refine ⟨(p n*d*k),rfl,z,fun i e g => ?_⟩
    have j : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e,g⟩
    have f (x : Tape) (u : nextBit^[5*(p n*d*k)] x ∈ V) : nextBit^[5*((p n*d*k)+i)] x ∈ U i := by
      rw [Nat.mul_add,Nat.add_comm,iterate_add_apply]
      exact mem_iInter₂.mp u.2 i j
    refine ⟨Or.inr ⟨?_,(f _ q).1,fun x v => (f x (r x v)).1⟩,?_⟩
    · rw [Nat.mul_add]
      exact Nat.add_pos_left p' _
    · by_cases q₀ : p n ∣ i
      · rw [snapshot,if_pos (dvd_add y q₀)]
        rintro _ ⟨_,⟨_,⟨x,en,rfl⟩,rfl⟩,rfl⟩
        rcases en with e|⟨rfl,_⟩
        · exact (f _ (r _ e)).2
        · exact (f _ q).2
      · simp only [snapshot,if_neg q₀,subset_univ]
  · intro t b h
    have v := (show t = 0 ∨ 5*t ∈ Chorus.move nextBit (beginTape A) K torch from b).resolve_left h.ne'
    refine ⟨(lit_from _ _).mp v.2.1,?_⟩
    by_cases q : p n ∣ t
    · rw [←grid_colour _ q]
      exact may_read (Or.inr ⟨rfl,h⟩)
    · rw [snapshot,if_neg q];exact mem_univ _
end
end Lens

#print axioms Lens.tape_zero
#print axioms Lens.may_read
#print axioms Lens.compressTime
#print axioms Lens.read_tape
