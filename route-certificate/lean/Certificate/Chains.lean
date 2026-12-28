import Certificate.Blockers

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Route.Design

variable {ι : Type} {S E : Finset ι} {i j : ι}
variable {d l u w a : ι → ℝ} {M R b z : ℝ}

/-- Every next duration would put the preceding route outside the
requested factor. The initial comparison is with the fallback. -/
def spaced (S : Finset ι) (d : ι → ℝ) (R : ℝ) : ℝ → List ι → Prop
  | _, [] => True
  | M, i :: is => i ∈ S ∧ R*d i < M ∧ spaced S d R (d i) is

def mass (w : ι → ℝ) (is : List ι) := (is.map w).sum

def raised (l w : ι → ℝ) (i : ι) := l i + w i

def pool (S : Finset ι) (d : ι → ℝ) (M R : ℝ) :=
  S.filter (fun i => R*d i < M)

theorem in_pool : i ∈ pool S d M R ↔ i ∈ S ∧ R*d i < M :=
  Finset.mem_filter

theorem fewer (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i) (hi : i ∈ pool S d M R) :
    (pool S d (d i) R).card < (pool S d M R).card := by
  obtain ⟨hs,he⟩ := in_pool.mp hi
  have hm := le_mul_of_one_le_left (hd _ hs).le hr
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨h,h'⟩ := in_pool.mp hj
    exact in_pool.mpr ⟨h,h'.trans (hm.trans_lt he)⟩
  intro h
  exact not_lt.mpr hm (in_pool.mp (h hi)).2

theorem empty_pool (he : ¬(pool S d M R).Nonempty) (l u : ι → ℝ) :
    risk S d l u M R = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨i,hi,hh⟩ := risk_iff.mp hb
  exact he ⟨i,in_pool.mpr ⟨hi,hh.2.2.1⟩⟩

/-- Greedy cover. Take the earliest lower endpoint among the dangerous
lengths, and then treat that duration as the new fallback. -/
theorem peel (hi : i ∈ pool S d M R)
    (h : ∀ j ∈ pool S d M R, l i ≤ l j) (u : ι → ℝ) :
    risk S d l u M R ⊆ Ico (l i) (u i) ∪ risk S d l u (d i) R := by
  intro b hb
  obtain ⟨j,hj,h₀,hl,hm,h'⟩ := risk_iff.mp hb
  rcases lt_or_ge b (u i) with hh|hh
  · exact Or.inl ⟨(h _ (in_pool.mpr ⟨hj,hm⟩)).trans hl,hh⟩
  have hlt : R*d j < d i :=
    lt_of_not_ge (fun he => (not_le.mpr (h' i (in_pool.mp hi).1 he)) hh)
  exact Or.inr (risk_iff.mpr ⟨j,hj,h₀,hl,hlt,h'⟩)

theorem maximizer (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, 0 ≤ w i) (M : ℝ) :
    ∃ P, spaced S d R M P ∧ ∀ Q, spaced S d R M Q → mass w Q ≤ mass w P := by
  suffices ∀ n : ℕ, ∀ v : ℝ, (pool S d v R).card ≤ n →
      ∃ P, spaced S d R v P ∧ ∀ Q, spaced S d R v Q → mass w Q ≤ mass w P from
    this _ M le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    refine ⟨[],trivial,?_⟩
    rintro (_|⟨i,is⟩) h
    · exact le_rfl
    have hx : i ∈ pool S d v R := in_pool.mpr ⟨h.1,h.2.1⟩
    exact (not_lt.mpr hv (Finset.card_pos.mpr ⟨i,hx⟩)).elim
  | succ n ih =>
    intro v hv
    by_cases he : (pool S d v R).Nonempty
    · have tails (i) (hi : i ∈ pool S d v R) := ih (d i)
        (Nat.le_of_lt_succ ((fewer hr hd hi).trans_le hv))
      choose! P hp hm using tails
      obtain ⟨i,hi,hh⟩ := Finset.exists_max_image _ (fun j => w j + mass w (P j)) he
      obtain ⟨hs,ht⟩ := in_pool.mp hi
      refine ⟨i::P i,⟨hs,ht,hp i hi⟩,?_⟩
      rintro (_|⟨j,js⟩) h
      · have hx := hm i hi [] trivial
        simp only [mass,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at hx ⊢
        exact add_nonneg (hw _ hs) hx
      have hj : j ∈ pool S d v R := in_pool.mpr ⟨h.1,h.2.1⟩
      exact (add_le_add le_rfl (hm j hj js h.2.2)).trans (hh _ hj)
    refine ⟨[],trivial,?_⟩
    rintro (_|⟨i,is⟩) h
    · exact le_rfl
    exact (he ⟨i,in_pool.mpr ⟨h.1,h.2.1⟩⟩).elim

end Route.Design
