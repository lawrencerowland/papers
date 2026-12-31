import LensLamp
/-! Failures of the progress test for an actual infinite clique are eventually confined to multiples of any prescribed level period. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : Set (Chips n)}

def holes (u : Tag) : Dates :=
  {t | 0 < t ∧ ∃ k, p k ≤ t ∧ t < p (k+1) ∧ check u k (rank t) ≠ 0}

theorem zero_safe (u : Tag) : 0 ∉ holes u := fun h => lt_irrefl _ h.1

theorem late_hole (v : certified A s i) (z : Hue) (m : ℕ) :
    ∃ N, ∀ t ≥ N, t ∈ holes (lit A s z) → p m ∣ t := by
  obtain ⟨k,w⟩ := good_check (z:=z) v m
  refine ⟨p k,fun t q e => ?_⟩
  obtain ⟨_,l,_,b,f⟩ := e
  have c : k ≤ l := le_of_not_gt fun x => (b.trans_le (expands.monotone x)).not_le q
  have u : m ≤ rank t := le_of_not_gt fun x => f (w _ c _ x.le)
  exact dvd_trans (divides u) (rank_div t)

theorem sparse (v : certified A s i) (z : Hue) : ¬PS (holes (lit A s z)) := by
  rintro ⟨h,b⟩
  obtain ⟨n,w⟩ := late_hole v z (h+h+1)
  obtain ⟨a,l,e⟩ := b n (h+1)
  obtain ⟨x,f,p',d⟩ := e a le_rfl (by omega)
  obtain ⟨y,g,q,r⟩ := e (a+h+1) (by omega) (by omega)
  have s' := Nat.le_of_dvd (show 0 < y-x by omega)
    (Nat.dvd_sub (show x ≤ y by omega) (w y (by omega) g) (w x (by omega) f))
  have := grows (h+h+1)
  omega


end
end Lens

#print axioms Lens.zero_safe
#print axioms Lens.late_hole
#print axioms Lens.sparse
