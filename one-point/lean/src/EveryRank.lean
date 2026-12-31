import RegularFailure
import TapePalettes
/-! The sections make simultaneous returns with each sufficiently large exact rank. The permitted waiting bound can depend on the rank. -/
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

def everyRank (x : Tape) (K : Set Tape) :=
  IsClosed K ∧ K.Nonempty ∧ ∀ O : Set Tape, IsOpen O → K ⊆ O → ∃ N, ∀ k ≥ N,
    Often (fun t => inBand clockSize k t ∧ t ∈ Chorus.move nextBit x K O)

def withinRequest (A : Bank) (s : Word) (z : Hue) (U : Shade) :=
  ∀ k, ∃ M, ∀ l ≥ M, ∃ x ∈ U, take k (z - request (lit A s z) l) = take k x

theorem rank_carries {x : Tape} (h : everyRank x K) : Chorus.carries nextBit x K := by
  refine ⟨h.1,h.2.1,fun O o u => ?_⟩
  obtain ⟨n,b⟩ := h.2.2 O o u
  exact (b n le_rfl).weaken fun _ r => r.2

def preciseRank (x : Tape) (K : Set Tape) :=
  ∀ k (O : Set Tape), (∀ z ∈ K, ∀ y : Tape, (∀ i < k, y.val i = z.val i) → y ∈ O) →
    Often (fun t => inBand clockSize k t ∧ t ∈ Chorus.move nextBit x K O)

theorem precise_palette (bb : B = A ∨ U = univ) (h : certified A s i) (e : z ∈ U)
    (m : withinRequest A s z U) :
    preciseRank (beginTape B) (litTape A s z '' U) := by
  intro k O r
  let V' := {y | ∃ x ∈ U, take k y = take k x}
  have d : B = A ∨ V' = univ := bb.imp_right fun q => by
    rw [show V' = {y | ∃ x ∈ U, take k y = take k x} from rfl,q]
    exact eq_univ_of_forall fun y => ⟨y,mem_univ _,rfl⟩
  obtain ⟨N,twin⟩ := eventually_twin d h (show z ∈ V' from ⟨z,e,rfl⟩) k (m k)
  apply stretch
  apply (strong_copies (lit A s z) k N).weaken
  rintro t ⟨p',l',d,u,a,b⟩
  have close (c : Hue) (j : c ∈ U) (y : Tape) (α : Reel) (f : y.val = stream α)
      (g : fit k (advance^[t] α) (copyOf A s z c)) : nextBit^[5*t] y ∈ O := by
    refine r _ (mem_image_of_mem _ j) _ (fun i m => ?_)
    rw [nextBit,Orbit.evaluate,f,stream_shift _ d a m]
    exact stream_fit g m
  refine ⟨⟨mul_dvd_mul_left _ d,fun q => u (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) q)⟩,
    by omega,?_,?_⟩
  · obtain ⟨x,⟨c,j,p⟩,v⟩ := twin t l' d u
    refine close c j _ (reel (dark B)) rfl (fun a m => ?_)
    rw [shift]
    change readAt k (reel (dark B) (t+a)) = readAt k (turn 0 (c-z) (reel (lit A s z) a))
    have g := m.trans (grows k)
    rw [v a g]
    exact preserve (b _ g) (by rw [map_sub,map_sub,p])
  · rintro _ ⟨c,j,rfl⟩
    refine close c j _ (copyOf A s z c) rfl (fun a m => ?_)
    rw [shift]
    exact preserve (b a (m.trans (grows k))) (b:=0) (f:=c-z) rfl

theorem rank_palette (bb : B = A ∨ U = univ) (h : certified A s i) (e : z ∈ U)
    (c : IsCompact U) (m : withinRequest A s z U) :
    everyRank (beginTape B) (litTape A s z '' U) := by
  have q := c.image (lit_cont A s z)
  refine ⟨q.isClosed,⟨_,z,e,rfl⟩,fun O o u => ?_⟩
  obtain ⟨l,D,_v,w,r⟩ := tape_near q o u
  refine ⟨l,fun k n => precise_palette bb h e m k O ?_⟩
  exact fun z j y p => r _ (w z j) y (fun i b => p i (b.trans_le n))

theorem branch_ready (h : pick s vault) (w : describes s H) (A : Bank) :
    withinRequest A s (H 0) (spanOf H) := by
  intro k
  obtain ⟨m,t⟩ := varying_row w k
  refine ⟨m,fun l v => ?_⟩
  by_cases j : issue l = vault
  · obtain ⟨i,c⟩ := t l v
    exact ⟨_,begins H i,by rw [vault_signal h j,sub_sub_cancel,c]⟩
  · exact ⟨_,begins H 0,by rw [quiet h j,sub_zero]⟩

end
end Lens

#print axioms Lens.rank_carries
#print axioms Lens.precise_palette
#print axioms Lens.rank_palette
#print axioms Lens.branch_ready
