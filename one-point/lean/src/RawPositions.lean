import ObservationTest
import BankReadback
/-! An arbitrarily long series of equally spaced measurements of the raw bits, starting arbitrarily late, reads any specified entry of the initial bank. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {A B : Bank} {i j n k t m a b : ℕ} {p₀ q₀ : ℕ × ℕ × ℕ} {H U : Dates}
variable {Y : Type} {R : Bank → ℕ → Y}


abbrev Address := ℕ × ℕ × ℕ
def answerAt (A : Bank) (q : Address) : Bool := A q.1 q.2.1 q.2.2
def rawAt (A : Bank) (t : ℕ) := (beginTape A).val t
def reads (R : Bank → ℕ → Y) (q : Address) : Dates :=
  {t | ∀ A B, R A t = R B t ↔ answerAt A q = answerAt B q}

theorem probe_block (d : 1 ≤ k) (l : i < p k) (h : p 1 ∣ i) (A : Bank) :
    screen (nextBit^[5*(whenCheck k+i)] (beginTape A)) 0 =
      (reel stock i).2.2 0 + probe (dark A) k 0 := by
  have v : p 1 ∣ whenCheck k := dvd_trans (divides d) (Nat.dvd_mul_right _ _)
  rw [read_colour (x:=beginTape A) (α:=reel (dark A)) rfl (dvd_add v h),
    test_bit (dark A) l]
  rfl

theorem probed_index (d : 1 ≤ k) (l : i < p k) (h : p 1 ∣ i) (f : paint k 0 = 1) :
    5*(whenCheck k+i)+(5*p 0+3) ∈ reads rawAt (issue k,row k,column k) := by
  intro A B
  have r : rawAt A (5*(whenCheck k+i)+(5*p 0+3)) = rawAt B (5*(whenCheck k+i)+(5*p 0+3)) ↔
      screen (nextBit^[5*(whenCheck k+i)] (beginTape A)) 0 =
      screen (nextBit^[5*(whenCheck k+i)] (beginTape B)) 0 := by
    rw [screen,screen,nextBit,Orbit.evaluate,Orbit.evaluate,rawAt,rawAt]
    cases (beginTape A).val (5*(whenCheck k+i)+(5*p 0+3)) <;>
      cases (beginTape B).val (5*(whenCheck k+i)+(5*p 0+3)) <;> simp [printBit]
  rw [r,probe_block d l h,probe_block d l h,add_right_inj]
  change (probe (dark A) k) 0 = (probe (dark B) k) 0 ↔ address A k = address B k
  simp only [probe,dark]
  cases x : address A k <;> cases y : address B k <;> simp [x,y,f]

theorem probe_runs (q : Address) : Frequent (reads rawAt q) (5*p 1) := by
  obtain ⟨i,a,b⟩ := q
  intro m L
  obtain ⟨j,r⟩ := sampled 1 (dot 0)
  have z : sample j 0 = 1 := (sees _).mp r 0 (by decide)
  obtain ⟨k,v,u,e,w,l⟩ := later i a b j (m+L+p 1+1)
  have c := grows k
  have g := extra_room k
  let s := 5*whenCheck k+(5*p 0+3)
  refine ⟨s,by dsimp only [s];omega,?_⟩
  intro t j₁ j₂
  let a' := (t-s)/5
  let d := p 1 * (a'/p 1+1)
  have h : a' < d ∧ d ≤ a'+p 1 := by
    have r' := Nat.mod_lt a' (pos 1)
    have := Nat.div_add_mod a' (p 1)
    dsimp only [d]
    rw [Nat.mul_succ]
    omega
  have y : d < p k := by dsimp only [a'] at h;omega
  have b' := probed_index (show 1 ≤ k by omega) y (dvd_mul_right _ _) (by rw [l,z])
  rw [u,e,w] at b'
  dsimp only [s,a'] at *
  exact ⟨_,b',by omega,by omega⟩

theorem read_again (q : Address) (m : ℕ) : ∃ t ∈ reads rawAt q, m ≤ t :=
  PS.late ⟨_,probe_runs q⟩ m

theorem differ_often (d : A ≠ B) : Frequent {t | rawAt A t ≠ rawAt B t} (5*p 1) := by
  obtain ⟨i,v⟩ := Function.ne_iff.mp d
  obtain ⟨a,v⟩ := Function.ne_iff.mp v
  obtain ⟨b,v⟩ := Function.ne_iff.mp v
  exact (probe_runs (i,a,b)).up (fun _ e z => v ((e A B).mp z))
end
end Lens

#print axioms Lens.probe_block
#print axioms Lens.probed_index
#print axioms Lens.probe_runs
#print axioms Lens.read_again
#print axioms Lens.differ_often
