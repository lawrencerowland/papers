import Retain

/-! A finite part of the surviving record can be kept exactly. -/
namespace Joint
noncomputable section
open Set Blue Classical

variable {S B A : Dates}

theorem Plan.uniform (D : Plan S) : Uniform D.result := by
  intro k
  let m := D.p (k+1)
  refine ⟨m+m,fun n => ?_⟩
  let a := m*(n/m+1)
  have x := Nat.mod_lt n (D.pos (k+1))
  change n%m < m at x
  have b : n = m*(n/m)+n%m := (Nat.div_add_mod _ _).symm
  have z : a = m*(n/m)+m := by simp only [a,Nat.mul_add,Nat.mul_one]
  let l := k+1+a+m
  have e : k+1 ≤ l := by dsimp [l];omega
  obtain ⟨j,h,p⟩ := D.embedded e (show D.p (k+1) ∣ a from Nat.dvd_mul_right _ _)
  change j+D.p k ≤ m at h
  refine ⟨a+j,by omega,by omega,fun i w => ?_⟩
  have r := w.trans (D.grow k)
  have g : a+(j+i) < D.p l := (show a+(j+i) ≤ l by dsimp only [l];omega).trans_lt (D.grow l)
  rw [Nat.add_assoc,D.letter g,D.letter r,p i r]

theorem AlignedReturns.keep (h : AlignedReturns S) (N : ℕ) :
    ∃ w : Bits, Uniform w ∧ (∀ i, w i = true → i ∈ S) ∧
      ∀ i ≤ N, w i = true ↔ i ∈ S := by
  obtain ⟨D,b⟩ := plan h N
  refine ⟨D.result,D.uniform,fun i => D.sound i i,fun i e => ?_⟩
  rw [D.letter (e.trans_lt b),Plan.level,decide_eq_true_eq]

theorem AlignedReturns.character :
    AlignedReturns S ↔ ∀ N : ℕ, ∃ w : Bits, Uniform w ∧ (∀ i, w i = true → i ∈ S) ∧
      ∀ i ≤ N, w i = true ↔ i ∈ S := by
  refine ⟨fun h => h.keep,fun h d e L => ?_⟩
  obtain ⟨w,u,p,r⟩ := h L
  let V : Set (Orbit.Phase w) := {x | ∀ i < L, x.val i = w i}
  have a : IsOpen V := (PiNat.isOpen_cylinder (fun _ => Bool) w L).preimage continuous_subtype_val
  have b : Orbit.start w ∈ V := fun _ _ => rfl
  apply (in_power (Orbit.minimal u) (Orbit.cont w) a b d e).weaken
  rintro t ⟨_,m,g⟩
  refine ⟨m,fun i s q => p _ ?_⟩
  have l := g i s
  rw [Orbit.evaluate] at l
  exact l.trans ((r _ s.le).mpr q)

def positive (S : Dates) :=
  ∀ L, Often (fun t => matchAt S L t)

theorem positive_power (h : positive S) : AlignedReturns S := by
  intro d e L
  let U (i : ℕ) := matchAt S L i
  let R (r : ℕ) := ∃ i, U i ∧ i%d = r
  let V := (Finset.range d).filter R
  have g (r) : ∃ i, r ∈ V → U i ∧ i%d = r := by
    by_cases l : r ∈ V
    · obtain ⟨i,m,z⟩ := (Finset.mem_filter.mp l).2
      exact ⟨i,fun _ => ⟨m,z⟩⟩
    · exact ⟨0,fun v => (l v).elim⟩
  choose f u using g
  let H := V.sup f
  obtain ⟨b,v⟩ := h (H+L)
  refine ⟨b+H,fun n => ?_⟩
  obtain ⟨t,l,k,w⟩ := v n
  have step {r} (a : r ∈ V) : U (f r+t) := by
    have y : f r ≤ H := Finset.le_sup (f:=f) a
    intro i h' z
    rw [Nat.add_comm (f r) t,Nat.add_assoc]
    exact w _ (by omega) ((u _ a).1 _ h' z)
  have shift {j : ℕ} (a : j*t%d ∈ V) :
      (f (j*t%d)+t)%d = ((j+1)*t)%d := by
    rw [Nat.succ_mul,Nat.add_mod,Nat.add_mod (j*t) t,(u _ a).2]
  have free (j : ℕ) : j*t%d ∈ V := by
    induction j with
    | zero =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ e),0,
        fun i _ q => by simpa using q,by simp⟩
    | succ j ih =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ e),_,step ih,shift ih⟩
  have a := free (d-1)
  have y : f ((d-1)*t%d) ≤ H := Finset.le_sup (f:=f) a
  refine ⟨f ((d-1)*t%d)+t,by omega,by omega,?_,step a⟩
  rw [Nat.dvd_iff_mod_eq_zero,shift a,Nat.sub_add_cancel e,Nat.mul_mod_right]

theorem positive_iff : positive S ↔ AlignedReturns S := by
  refine ⟨positive_power,fun g L => ?_⟩
  exact (g 1 Nat.zero_lt_one L).weaken fun _ q => q.2

end
end Joint

#print axioms Joint.Plan.uniform
#print axioms Joint.AlignedReturns.keep
#print axioms Joint.AlignedReturns.character
#print axioms Joint.positive_power
#print axioms Joint.positive_iff
