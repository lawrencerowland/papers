import Stacks
/-! The distinguished words converge by extension. Every higher block splits into earlier ones and every block is seen in the next distinguished word. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Blue.Signal
variable {F G : Set Block} {x y z : Block} {i j k g a m n : ℕ}

theorem primary_word (n : ℕ) : primary n ∈ stockpile n := (catalog n).chosen

theorem extend_word (h : x ∈ stockpile n) (g : ℕ) (b : g ≤ 1) :
    Signal.join x g (passage (catalog n)) ∈ stockpile (n+1) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp b with rfl|rfl
  · exact Or.inl (mem_image_of_mem (fun v => Signal.join v 0 (passage (catalog n))) h)
  · exact Or.inr (mem_image_of_mem (fun v => Signal.join v 1 (passage (catalog n))) h)

theorem primary_next (n : ℕ) :
    primary (n+1) = Signal.join (primary n) 0 (passage (catalog n)) := rfl

theorem occurs_inside (h : x ∈ stockpile n) (b : y ∈ stockpile (n+1)) :
    ∃ t, At x y t := by
  obtain ⟨a,u⟩ := (compiled (catalog n)).choose_spec.2 x h
  rcases b with ⟨z,_,rfl⟩|⟨z,_,rfl⟩
  · exact ⟨_,u.thenAt (Signal.back z 0 (passage (catalog n)))⟩
  · exact ⟨_,u.thenAt (Signal.back z 1 (passage (catalog n)))⟩

theorem split_next (h : x ∈ stockpile (n+1)) : assembled (stockpile n) x := by
  have w : assembled (stockpile n) (passage (catalog n)) := (compiled (catalog n)).choose_spec.1
  rcases h with ⟨y,a,rfl⟩|⟨y,a,rfl⟩
  · exact .add (by decide) (.piece a) w
  · exact .add (by decide) (.piece a) w

theorem split_blocks (h : m ≤ n) (a : x ∈ stockpile n) : assembled (stockpile m) x := by
  induction n,h using Nat.le_induction generalizing x with
  | base => exact .piece a
  | succ n _ ih => exact assembled_down (split_next a) (fun _ b => ih b)

theorem primary_prefix (h : m ≤ n) : At (primary m) (primary n) 0 := by
  induction n,h using Nat.le_induction with
  | base => exact At.self _
  | succ n _ ih =>
    rw [primary_next]
    exact ih.thenAt (Signal.front _ _ _)

theorem primary_long (n : ℕ) : n < (primary n).n := by
  induction n with
  | zero => exact (primary 0).pos
  | succ n ih =>
    rw [primary_next]
    have := (passage (catalog n)).pos
    change n+1 < (primary n).n + 0 + (passage (catalog n)).n
    omega

def commonTape : Word := fun i => (primary i).val i

theorem primary_read (h : i < (primary n).n) :
    commonTape i = (primary n).val i := by
  unfold commonTape
  rcases le_total i n with l|l
  · simpa using ((primary_prefix l).read i (primary_long _)).symm
  · simpa using (primary_prefix l).read i h

theorem inside_tape (a : x ∈ stockpile n) :
    ∃ t, ∀ i < x.n, commonTape (t+i) = x.val i := by
  obtain ⟨t,b⟩ := occurs_inside a (primary_word (n+1))
  refine ⟨t,fun i h => ?_⟩
  have := b.fits
  rw [primary_read (n:=n+1) (by omega),b.read i h]
end
end Lens

#print axioms Lens.primary_word
#print axioms Lens.extend_word
#print axioms Lens.primary_next
#print axioms Lens.occurs_inside
#print axioms Lens.split_next
#print axioms Lens.split_blocks
#print axioms Lens.primary_prefix
#print axioms Lens.primary_long
#print axioms Lens.primary_read
#print axioms Lens.inside_tape
