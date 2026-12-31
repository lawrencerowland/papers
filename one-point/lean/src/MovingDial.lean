import ColourDial
/-! One fixed open condition on the dial and the tape positions. On any single layer, finite prefixes of both readings decide the result. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}

def dialTarget (r : ℕ → ℕ) (z : Hue) := dialLamp r rule₀ rule₁ (allowance z)

theorem rewrite_colour (y : Hue) :
    writeCode (codeOf y) y = y := by
  funext i
  simp only [writeCode,codeOf]
  split
  · rfl
  split
  · next h => rw [show 2*((i-3)/2)+3 = i by omega]
  · rfl

theorem short_write (e : take n z = take n y) (c : Hue) :
    take n (writeCode z c) = take n (writeCode y c) := by
  funext i
  change writeCode z c i.val = writeCode y c i.val
  rw [writeCode,writeCode]
  split
  · rfl
  split
  · exact congrFun e ⟨(i.val-3)/2,by omega⟩
  · rfl

theorem allowance_prefix (e : take n z = take n y) :
    take n '' allowance z ⊆ take n '' allowance y := by
  rintro _ ⟨c,h,rfl⟩
  rcases h with b|⟨m,j,p⟩
  · exact ⟨c,allowance_in _ b,rfl⟩
  refine ⟨writeCode y c,Or.inr ⟨m,j,code_written _ _⟩,?_⟩
  rw [←short_write e,←p,rewrite_colour]

theorem near_pair (n : ℕ) :
    IsClopen {p : Hue × Hue | p.2 ∈ shadeNear n (allowance p.1)} := by
  let S := {p : Chips n × Chips n | p.2 ∈ take n '' allowance (pad p.1)}
  let f := fun p : Hue × Hue => (take n p.1,take n p.2)
  have c : Continuous f := ((take_cont _).comp continuous_fst).prod_mk
    ((take_cont _).comp continuous_snd)
  have w : IsClopen S := ⟨isClosed_discrete _,isOpen_discrete _⟩
  have e : {p : Hue × Hue | p.2 ∈ shadeNear n (allowance p.1)} = f ⁻¹' S := by
    ext p
    have a := take_pad (take n p.1)
    exact ⟨fun h => allowance_prefix a.symm h,fun h => allowance_prefix a h⟩
  rw [e]
  exact w.preimage c

theorem dial_joint (r : ℕ → ℕ) (n : ℕ) :
    IsClopen {p : Hue × Tape | p.2 ∈ layer r n ∩
      screened (dialRule rule₀ rule₁ (allowance p.1) n)} := by
  unfold dialRule
  by_cases a : n ∈ share 0
  · simp only [if_pos a]
    exact ((layer_clopen r n).inter (screen_closed_open first_rules.1)).preimage continuous_snd
  by_cases b : n ∈ share 1
  · simp only [if_neg a,if_pos b]
    exact ((layer_clopen r n).inter (screen_closed_open first_rules.2)).preimage continuous_snd
  simp only [if_neg a,if_neg b]
  have t := (first_rules.1.union first_rules.2).preimage screen_cont
  have d : Continuous (fun p : Hue × Tape => (p.1,screen p.2)) :=
    continuous_fst.prod_mk (screen_cont.comp continuous_snd)
  exact ((layer_clopen r n).preimage continuous_snd).inter
    ((torch_clopen.preimage continuous_snd).inter
      ((t.preimage continuous_snd).inter ((near_pair n).preimage d)))

theorem dial_open (r : ℕ → ℕ) : IsOpen {p : Hue × Tape | p.2 ∈ dialTarget r p.1} := by
  let B := (Prod.snd : Hue × Tape → Tape) ⁻¹' screened (rule₀ ∩ rule₁)
  have b : IsOpen B := (screen_closed_open (first_rules.1.inter first_rules.2)).2.preimage continuous_snd
  have e : {p : Hue × Tape | p.2 ∈ dialTarget r p.1} =
      B ∪ ⋃ n, {p : Hue × Tape | p.2 ∈ layer r n ∩
        screened (dialRule rule₀ rule₁ (allowance p.1) n)} := by
    ext p
    simp only [B,mem_union,mem_iUnion,mem_preimage,mem_setOf,dialTarget,dialLamp]
  rw [e]
  exact b.union (isOpen_iUnion fun n => (dial_joint _ n).2)

end
end Lens

#print axioms Lens.rewrite_colour
#print axioms Lens.short_write
#print axioms Lens.allowance_prefix
#print axioms Lens.near_pair
#print axioms Lens.dial_joint
#print axioms Lens.dial_open
