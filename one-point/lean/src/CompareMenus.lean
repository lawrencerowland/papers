import ShortDials
/-! An added finite list has no effect on the four ordinary columns or on diary membership. Only its budget of entry is newly visible. -/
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

theorem added_any {b : Prop} (h : indexedMenu (dialCatalogue a R) w)
    (g : indexedMenu (pricedDials a R B) u) (e : IsClosed D) (l : D ≠ univ)
    (d : Chorus.found nextBit (w q) (screened D) ↔ b)
    (p : ∀ n z, (q,z) ∈ B (n+1) → range (shortList (dialList z) (n+1)) ⊆ D → b) :
    Chorus.found nextBit (u q) (screened D) ↔ b := by
  rw [menu_any h e l] at d
  rw [menu_any g e l]
  constructor
  · rintro ⟨H,r,j⟩
    rcases priced_lookup.mp r with r|⟨n,z,v,rfl⟩
    · exact d.mp ⟨H,r,j⟩
    · exact p n z v j
  intro r
  obtain ⟨H,v,j⟩ := d.mpr r
  exact ⟨H,Or.inl v,j⟩

theorem added_finite {b : Prop} (h : indexedMenu (dialCatalogue a R) w)
    (g : indexedMenu (pricedDials a R B) u) (l : D ≠ univ)
    (d : finiteTest nextBit (w q) (screened D) m ↔ b)
    (p : ∀ n z, n+1 ≤ m → (q,z) ∈ B (n+1) → range (shortList (dialList z) (n+1)) ⊆ D → b) :
    finiteTest nextBit (u q) (screened D) m ↔ b := by
  rw [menu_price h l] at d
  rw [menu_price g l]
  constructor
  · rintro ⟨H,r,j,y⟩
    rcases priced_lookup.mp r with r|⟨n,z,v,rfl⟩
    · exact d.mp ⟨H,r,j,y⟩
    · exact p n z (price_lower (dial_list_inj z) y) v j
  intro r
  obtain ⟨H,v,j,y⟩ := d.mpr r
  exact ⟨H,Or.inl v,j,y⟩

theorem fits_any (g : indexedMenu S u) (q : P) (z : Hue) :
    (Chorus.found nextBit (u q) (screened rule₀) ∨ Chorus.found nextBit (u q) (screened rule₁) ∨
      Chorus.found nextBit (u q) (screened (allowance z))) ↔
    ∃ H, (q,H) ∈ S ∧ fitsDial H z := by
  rw [menu_any g first_rules.1.1 proper_rules.2.2.1,menu_any g first_rules.2.1 proper_rules.2.2.2,
    menu_any g (allowance_closed z) (allowance_proper z)]
  constructor
  · rintro (⟨H,l,d⟩|⟨H,l,d⟩|⟨H,l,d⟩)
    · exact ⟨_,l,Or.inl d⟩
    · exact ⟨_,l,Or.inr (Or.inl d)⟩
    · exact ⟨_,l,Or.inr (Or.inr d)⟩
  rintro ⟨H,v,(r|r|r)⟩
  · exact Or.inl ⟨_,v,r⟩
  · exact Or.inr (Or.inl ⟨_,v,r⟩)
  · exact Or.inr (Or.inr ⟨_,v,r⟩)

theorem same_date_answer (b : dialCostLaw a R B) (h : indexedMenu (dialCatalogue a R) w)
    (g : indexedMenu (pricedDials a R B) u) (q : P) (z : Hue) :
    (Chorus.found nextBit (u q) (screened rule₀) ∨ Chorus.found nextBit (u q) (screened rule₁) ∨
      Chorus.found nextBit (u q) (screened (allowance z))) ↔ (q,z) ∈ R := by
  rw [fits_any g]
  have e := (fits_any h q z).symm.trans (dial_answer b.base h q z)
  constructor
  · rintro ⟨H,r,l⟩
    rcases priced_lookup.mp r with v|⟨k,y,p,rfl⟩
    · exact e.mp ⟨H,v,l⟩
    · exact picked_dial l ▸ b.succeeds _ p
  intro v
  obtain ⟨H,r,l⟩ := e.mpr v
  exact ⟨H,Or.inl r,l⟩
end
end Lens

#print axioms Lens.added_any
#print axioms Lens.added_finite
#print axioms Lens.fits_any
#print axioms Lens.same_date_answer
