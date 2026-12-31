import BankReadback
/-! For a total relation the branch names distinguish the inputs even when the allowed palettes coincide. The first component of each coded branch is determined by the second. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set State} {W : Dates} {D : Set Hue}
variable {F : ℕ → Set P} {E : Shade → Set P}

theorem exclusive (v : Continuous j₀) (w : Injective j₀) (a : AnalyticSet S) :
    ∃ C : ClosedInput, IsClosed C ∧ depicts C j₀ S ∧
      ∀ x x' y, (x,y) ∈ C → (x',y) ∈ C → x = x' := by
  rw [AnalyticSet] at a
  rcases a with rfl|⟨f,c,rfl⟩
  · exact ⟨∅,isClosed_empty,⟨fun _ _ e => e.elim,fun _ _ e => e.elim⟩,fun _ _ _ h => h.elim⟩
  let D : ClosedInput := {p | j₀ (f (tailCode p.2)).1 = p.1} ∩
    ⋂ n : ℕ, {p | (p.2 n).unpair.1 = number n (f (tailCode p.2)).2}
  have u : Continuous (fun p : Baire × Baire => f (tailCode p.2)) :=
    c.comp (tail_cont.comp continuous_snd)
  refine ⟨D,(isClosed_eq (v.comp u.fst) continuous_fst).inter (isClosed_iInter fun n => ?_),⟨?_,?_⟩,?_⟩
  · have l : Continuous (fun i : ℕ => i.unpair.1) := continuous_of_discreteTopology
    exact isClosed_eq (l.comp ((continuous_apply n).comp continuous_snd)) ((number_cont n).comp u.snd)
  · rintro x y ⟨l,b⟩
    exact ⟨_,⟨tailCode y,Prod.ext (w l) rfl⟩,fun n => mem_iInter.mp b n⟩
  · rintro x H ⟨b,e⟩
    obtain rfl : x = (f b).1 := (congrArg Prod.fst e).symm
    obtain rfl : H = (f b).2 := (congrArg Prod.snd e).symm
    let y := fun n => Nat.pair (number n (f b).2) (b n)
    have r : tailCode y = b := by ext n;simp [tailCode,y]
    have d : packed y (f b).2 := by intro n;simp [y]
    refine ⟨y,⟨?_,mem_iInter.mpr fun n => ?_⟩,d⟩
    · change j₀ (f (tailCode y)).1 = _
      rw [r]
    · change (y n).unpair.1 = number n (f (tailCode y)).2
      rw [r,d n]
  · exact fun _ _ _ a b => a.1.symm.trans b.1

theorem distinct_tapes (v : Continuous j₀) (w : Injective j₀) (a : AnalyticSet S)
    (l : ∀ q, ∃ H, (q,H) ∈ S) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      (∀ q D, available nextBit torch screen (u q) D ↔
        D = univ ∨ ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D) ∧
      sections nextBit torch screen u S := by
  obtain ⟨C,d,b,p⟩ := exclusive v w a
  refine ⟨_,begin_cont.comp (deposit_cont.comp ((continuous_graph C).comp v)),?_,fun _ => mem_range_self _,
    fun _ _ => permitted_tape d b,fun _ _ => tape_section b⟩
  intro q x h
  obtain ⟨H,y⟩ := l q
  obtain ⟨o,e,_⟩ := b.2 _ _ y
  have u := congrFun (bank_injective h) vault
  simp only [comp_apply,deposited] at u
  exact w (p _ _ _ e (same_branch d e u))
end
end Lens

#print axioms Lens.exclusive
#print axioms Lens.distinct_tapes
