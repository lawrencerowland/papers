import EnteringWindows
/-! The original list programme has the stronger precision property, including its full-colour default. -/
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

def precisePlan (x : Tape) (D : Shade) :=
  ∃ K ⊆ screened D, IsCompact K ∧ K ⊆ alignedStarts ∧ preciseRank x K

def dialReady (x : Tape) := completeStart x ∧
  ∀ D, Chorus.found nextBit x (screened D) → precisePlan x D

theorem precise_case (bb : B = A ∨ U = univ) (h : certified A s i) (e : z ∈ U)
    (c : IsCompact U) (m : withinRequest A s z U) (l : U ⊆ D) : precisePlan (beginTape B) D := by
  refine ⟨_,?_,c.image (lit_cont A s z),?_,precise_palette bb h e m⟩
  · rintro _ ⟨y,t,rfl⟩
    refine ⟨light_on _ _ _ _,?_⟩
    change screen (litTape A s z y) ∈ D
    rw [own_screen]
    exact l t
  · rintro _ ⟨y,_,rfl⟩
    exact lit_aligned _ _ _ _

theorem dial_ready (a : IsClosed C) (b : depicts C j₀ S) (q : P) :
    dialReady (beginTape (deposit (Nodes.graph C (j₀ q)))) := by
  refine ⟨complete_start a b q,fun D e => ?_⟩
  rcases (permitted_tape a b).mp ((allowed_iff _ _).mpr e) with rfl|⟨H,v,d⟩
  · have h : HasClique (allGraph 0) :=
      ⟨univ,fun n => ⟨n,mem_univ _,le_rfl⟩,fun _ _ _ _ _ => rfl⟩
    obtain ⟨s,t⟩ := code_exists h
    exact precise_case (Or.inr rfl) t (mem_univ (0:Hue)) isCompact_univ
      (fun k => ⟨0,fun l _ => ⟨_,mem_univ _,rfl⟩⟩) Subset.rfl
  obtain ⟨o,r,w⟩ := b.2 _ _ v
  obtain ⟨s,p,g,y⟩ := select_branch r vault
  let A := deposit (Nodes.graph C (j₀ q))
  have h : certified A s vault := ⟨p,by dsimp only [A];rwa [deposited]⟩
  exact precise_case (Or.inl rfl) h (begins H 0) isClosed_closure.isCompact
    (branch_ready p (along g y w) _) d

theorem fixed_side {r : ℕ → ℕ} {I : Dates} {M : Shade} {X : Tape}
    (g : largeSteps r) (x : dialReady X) (o : IsClopen D) (w : I.Infinite)
    (b : ∀ n ∈ I, dialRule U V M n = D) (h : Chorus.found nextBit X (screened D)) :
    Diary nextBit X (dialLamp r U V M) ∈ central :=
  larger_diary (fixed_in _ b) ((screened_layer x.1.1 o g.2.1 w).mpr h)

theorem three_sufficient {r : ℕ → ℕ} {M : Shade} {X : Tape} (g : largeSteps r)
    (x : dialReady X) (a : IsClopen U) (b : IsClopen V) (d : M ⊆ U ∪ V)
    (h : Chorus.found nextBit X (screened U) ∨ Chorus.found nextBit X (screened V) ∨
      Chorus.found nextBit X (screened M)) : Diary nextBit X (dialLamp r U V M) ∈ central := by
  rcases h with v|v|v
  · exact fixed_side g x a (share_infinite 0) (fun _ s => rule_left s _ _ _) v
  · exact fixed_side g x b (share_infinite 1) (fun _ s => rule_right s _ _ _) v
  obtain ⟨K,m,p,f,u⟩ := x.2 _ v
  exact third_success g a b d (board_aligned x.1.1.1) f m u p

end
end Lens

#print axioms Lens.precise_case
#print axioms Lens.dial_ready
#print axioms Lens.fixed_side
#print axioms Lens.three_sufficient
