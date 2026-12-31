import CompareMenus
/-! The finite answer associated with a dial can be set independently at every price from two marks onwards, subject to the necessary inclusions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P} {B : ℕ → Set (P × Hue)}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}
variable {w : P → Tape}

theorem fits_finite (g : indexedMenu S u) (q : P) (z : Hue) (n : ℕ) :
    (finiteTest nextBit (u q) (screened rule₀) n ∨ finiteTest nextBit (u q) (screened rule₁) n ∨
      finiteTest nextBit (u q) (screened (allowance z)) n) ↔
    ∃ H, (q,H) ∈ S ∧ affordable n H ∧ fitsDial H z := by
  rw [menu_price g proper_rules.2.2.1,menu_price g proper_rules.2.2.2,
    menu_price g (allowance_proper z)]
  constructor
  · rintro (⟨H,l,d,a⟩|⟨H,l,d,a⟩|⟨H,l,d,a⟩)
    · exact ⟨_,l,a,Or.inl d⟩
    · exact ⟨_,l,a,Or.inr (Or.inl d)⟩
    · exact ⟨_,l,a,Or.inr (Or.inr d)⟩
  rintro ⟨H,v,a,(r|r|r)⟩
  · exact Or.inl ⟨_,v,r,a⟩
  · exact Or.inr (Or.inl ⟨_,v,r,a⟩)
  · exact Or.inr (Or.inr ⟨_,v,r,a⟩)

theorem dial_entry_answer (d : largeSteps r) (b : dialCostLaw a R B)
    (g : indexedMenu (pricedDials a R B) u) (n : ℕ) (q : P) (z : Hue) :
    entryCost nextBit (u q) (dialTarget r z) n ↔ (q,z) ∈ B n := by
  rw [dialTarget,three_prices d first_rules.1 first_rules.2 (allowance_in z)
    (allowance_closed z) (allowance_out z) (g.1 q).1.1,fits_finite g]
  constructor
  · rintro ⟨H,h,v,l⟩
    rcases priced_short h v with ⟨m,j,f,rfl⟩|⟨m,j,f,rfl⟩|⟨k,y,j,f,rfl⟩
    · exact b.increase j (b.includes _ _ _ f)
    · cases m with
      | zero => exact b.increase j (b.first _ _ f)
      | succ m =>
        rcases l with p|p|p
        · exact (mixed_out.1 (p (on_short _ (Nat.zero_le _)))).elim
        · exact (mixed_out.2 (p (on_short _ (Nat.succ_pos _)))).elim
        · exact (excluded_mixed z (p (on_short _ (Nat.zero_le _)))).elim
    · exact picked_dial l ▸ b.increase j f
  intro v
  cases n with
  | zero =>
    have e := b.below _ _ _ v
    exact ⟨_,Or.inl (lookup_dial.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,e,rfl⟩)))))),
      short_cost _ _,Or.inr (Or.inl mixed_first)⟩
  | succ n =>
    exact ⟨_,priced_lookup.mpr (Or.inr ⟨n,z,v,rfl⟩),short_cost _ _,
      Or.inr (Or.inr ((short_in _ _).trans (dial_allowed z)))⟩
end
end Lens

#print axioms Lens.fits_finite
#print axioms Lens.dial_entry_answer
