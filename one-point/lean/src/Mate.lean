import TapePalettes
import SinglePoint
/-! Every analytic relation is the exact relation of available colours of single syndetically proximal lit companions, with a fixed torch and positive diary. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric
variable {j : P → Baire} {q : P} [Layout]
variable {R : Set (P × Hue)} {z : Hue}

def plainBook (x : Hue) : Album := fun _ => x

theorem plain_span (x : Hue) : spanOf (plainBook x) = {x} := by
  have h : range (plainBook x) = {x} := by
    ext y
    exact ⟨by rintro ⟨i,rfl⟩;exact rfl,by rintro rfl;exact ⟨0,rfl⟩⟩
  rw [spanOf,h,closure_singleton]

theorem singleton_proper (x : Hue) : ({x} : Shade) ≠ univ := by
  intro e
  have b : dot 0 = x := show dot 0 ∈ ({x} : Shade) by rw [e];exact mem_univ _
  have d : dot 1 = x := show dot 1 ∈ ({x} : Shade) by rw [e];exact mem_univ _
  exact (Nat.zero_ne_one (dot_inj (b.trans d.symm)))

def mate [TopologicalSpace X] (T : X → X) (L : Set X) (c : X → Hue) (x : X) (z : Hue) :=
  ∃ y ∈ L, c y = z ∧ Chorus.nearPair T x y

theorem alone (v : Continuous j) (w : Injective j) (a : AnalyticSet R) :
    ∃ u : P → Tape, Continuous u ∧ (∀ q, u q ∈ board ∧ u q ∈ strip) ∧
      (∀ q D, available nextBit torch screen (u q) D ↔
        D = univ ∨ ∃ z ∈ D, (q,z) ∈ R) ∧
      ∀ q z, mate nextBit torch screen (u q) z ↔ (q,z) ∈ R := by
  let e : P × Hue → P × Album := fun p => (p.1,plainBook p.2)
  have b : Continuous e := continuous_fst.prod_mk (continuous_pi fun _ => continuous_snd)
  obtain ⟨u,c,l,h,g⟩ := direct_tape v w (a.image_of_continuous b)
  have d (q : P) (D : Shade) : available nextBit torch screen (u q) D ↔
      D = univ ∨ ∃ z ∈ D, (q,z) ∈ R := by
    rw [h]
    apply or_congr_right
    constructor
    · rintro ⟨H,⟨⟨q',z⟩,t,p⟩,f⟩
      change (q',plainBook z) = (q,H) at p
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      rw [plain_span] at f
      exact ⟨_,f (mem_singleton z),t⟩
    · rintro ⟨z,t,p⟩
      exact ⟨_,⟨(q,z),p,rfl⟩,by change spanOf (plainBook z) ⊆ _;rwa [plain_span,singleton_subset_iff]⟩
  refine ⟨u,c,fun q => ⟨l q,on_board (l q)⟩,d,fun q z => ?_⟩
  constructor
  · rintro ⟨y,h,rfl,t⟩
    have r : available nextBit torch screen (u q) {screen y} :=
      ⟨{y},singleton_subset_iff.mpr h,Chorus.singleton_back continuous_next tape_minimal t,by simp⟩
    obtain ⟨x,b,z⟩ := ((d _ _).mp r).resolve_left (singleton_proper _)
    rwa [show x = screen y from b] at z
  · intro r
    obtain ⟨f,_,p,t,w⟩ := g q (plainBook z) ⟨(q,z),r,rfl⟩
    have m := w {z} isClosed_singleton (by rw [plain_span])
    rw [image_singleton] at m
    exact ⟨_,t (mem_range_self z),p z,Chorus.singleton_forward m⟩
end
end Lens

#print axioms Lens.plain_span
#print axioms Lens.singleton_proper
#print axioms Lens.alone
