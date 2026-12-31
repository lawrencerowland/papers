import PrimaryBlocks
/-! Uniform recurrence and all displacements of finite prefixes, with a fixed continuation. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Blue.Signal
variable {F G : Set Block} {x y z : Block} {i j k g a m n : ℕ}

theorem common_uniform : Uniform commonTape := by
  intro k
  obtain ⟨L,b⟩ := ((catalog (k+1)).small.image Block.n).bddAbove
  have w : ∀ y ∈ stockpile (k+1), Block.n y ≤ L := fun _ v => b (mem_image_of_mem _ v)
  refine ⟨L+1+L,fun a => ?_⟩
  let N := a+L+(k+1)
  have d := primary_long N
  obtain ⟨y,h,t,p,u,l⟩ := assembled_near
    (split_blocks (show k+1 ≤ N by dsimp [N];omega) (primary_word N))
    (show a+L ≤ (primary N).n by dsimp [N] at *;omega)
  obtain ⟨s,g⟩ := occurs_inside (primary_word k) h
  have v := g.thenAt p
  have y₁ := w y h
  have e := g.fits
  have f := v.fits
  have r := primary_long k
  refine ⟨t+s,by omega,by omega,fun i j => ?_⟩
  rw [primary_read (n:=N) (by omega),v.read _ (by omega),primary_read (n:=k) (by omega)]

theorem add_spaces (k d : ℕ) :
    ∃ x ∈ stockpile (k+d), At (primary k) x 0 ∧ x.n = (primary (k+d)).n + d := by
  induction d with
  | zero => exact ⟨_,primary_word k,At.self _,rfl⟩
  | succ d ih =>
    obtain ⟨x,h,a,u⟩ := ih
    refine ⟨_,extend_word h 1 le_rfl,a.thenAt (Signal.front _ _ _),?_⟩
    rw [Nat.add_succ k,primary_next]
    simp only [Signal.join]
    omega

def spliced (d : ℕ) (x : Block) : Word :=
  fun i => if i < x.n then x.val i else commonTape (i-d)

theorem same_splice (e : x.n = (primary n).n + m) :
    spliced m x = spliced m (Signal.join x 0 (passage (catalog n))) := by
  let R := passage (catalog n)
  let Y := Signal.join x 0 R
  have a : Y.n = x.n+0+R.n := rfl
  have b : (primary (n+1)).n = (primary n).n+0+R.n := rfl
  funext i
  change spliced m x i = spliced m Y i
  by_cases u : i < x.n
  · have p := (Signal.front x 0 R).read i u
    rw [Nat.zero_add] at p
    simp only [spliced,if_pos u,if_pos (show i < Y.n by omega)]
    exact p.symm
  by_cases v : i < Y.n
  · simp only [spliced,if_neg u,if_pos v]
    rw [primary_read (n:=n+1) (by omega)]
    have w : i-x.n < R.n := by omega
    have l : Y.val i = R.val (i-x.n) := by
      have p := (Signal.back x 0 R).read (i-x.n) w
      rwa [show x.n + 0 + (i-x.n) = i by omega] at p
    rw [l,primary_next]
    have p := (Signal.back (primary n) 0 R).read (i-x.n) w
    rw [show (primary n).n + 0 + (i-x.n) = i-m by omega] at p
    exact p
  simp only [spliced,if_neg u,if_neg v]
end
end Lens

#print axioms Lens.common_uniform
#print axioms Lens.add_spaces
#print axioms Lens.same_splice
