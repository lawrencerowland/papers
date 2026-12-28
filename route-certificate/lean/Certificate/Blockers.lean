import Certificate.Extent

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Route.Design

variable {ι : Type} {S E : Finset ι} {i j : ι}
variable {d l u w a : ι → ℝ} {M R b z : ℝ}

/-- Here the options have identities. In addition to S there is a known
fallback of length M and climb 400. Only budgets b ≥ 400 are counted. -/
def possible (S : Finset ι) (l u a : ι → ℝ) :=
  ∀ i ∈ S, l i ≤ a i ∧ a i ≤ u i

def good (S : Finset ι) (d : ι → ℝ) (M R b : ℝ) (a : ι → ℝ) (x : ℝ) :=
  x ≤ R*M ∧ ∀ i ∈ S, a i ≤ b → x ≤ R*d i

/-- A single label, fixed before any of the uncertain climbs are resolved. -/
def solution (S : Finset ι) (d l u : ι → ℝ) (M R b : ℝ) :=
  (∀ a, possible S l u a → good S d M R b a M) ∨
    ∃ j ∈ S, ∀ a, possible S l u a → a j ≤ b ∧ good S d M R b a (d j)

def safeLengths (S : Finset ι) (d u : ι → ℝ) (M b : ℝ) :=
  {x | x = M ∨ ∃ j ∈ S, d j = x ∧ u j ≤ b}

theorem safe_finite (S : Finset ι) (d u : ι → ℝ) (M b : ℝ) :
    (safeLengths S d u M b).Finite := by
  refine ((S.finite_toSet.image d).insert M).subset ?_
  rintro x (rfl|⟨j,hj,hj',_⟩)
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ⟨j,hj,hj'⟩

theorem solution_iff (hw : ∀ i ∈ S, l i ≤ u i) :
    solution S d l u M R b ↔ ∃ x ∈ safeLengths S d u M b, good S d M R b l x := by
  have hl : possible S l u l := fun _ h => ⟨le_rfl,hw _ h⟩
  have hu : possible S l u u := fun _ h => ⟨hw _ h,le_rfl⟩
  have transfer (x) (h : good S d M R b l x) (a) (ha : possible S l u a) :
      good S d M R b a x :=
    ⟨h.1,fun i hi h' => h.2 i hi ((ha _ hi).1.trans h')⟩
  constructor
  · rintro (h|⟨j,hj,h⟩)
    · exact ⟨M,Or.inl rfl,h l hl⟩
    exact ⟨d j,Or.inr ⟨j,hj,rfl,(h u hu).1⟩,(h l hl).2⟩
  rintro ⟨x,(rfl|⟨j,hj,rfl,h⟩),hx⟩
  · exact Or.inl (transfer _ hx)
  exact Or.inr ⟨j,hj,fun a ha => ⟨(ha _ hj).2.trans h,transfer _ hx a ha⟩⟩

/-- The length of i is dangerous only while it might be affordable and
no option guaranteed to fit is close enough to compete with it. -/
def block (S : Finset ι) (d l u : ι → ℝ) (M R : ℝ) (i : ι) :=
  {b | 400 ≤ b ∧ l i ≤ b ∧ R*d i < M ∧ ∀ j ∈ S, d j ≤ R*d i → b < u j}

def risk (S : Finset ι) (d l u : ι → ℝ) (M R : ℝ) :=
  ⋃ i ∈ S, block S d l u M R i

theorem risk_iff : b ∈ risk S d l u M R ↔ ∃ i ∈ S, b ∈ block S d l u M R i := by
  simp only [risk,mem_iUnion,exists_prop]

theorem blocks_self (hr : 1 ≤ R) (hd : 0 < d i)
    (hi : i ∈ S) (h : b ∈ block S d l u M R i) : b < u i :=
  h.2.2.2 i hi (le_mul_of_one_le_left hd.le hr)

theorem risk_criterion (hM : 0 < M) (hr : 1 ≤ R) (hw : ∀ i ∈ S, l i ≤ u i) :
    b ∈ risk S d l u M R ↔ 400 ≤ b ∧ ¬solution S d l u M R b := by
  rw [solution_iff hw,risk_iff]
  have hmem : M ∈ safeLengths S d u M b := Or.inl rfl
  constructor
  · rintro ⟨i,hi,hb,hl,hM',hc⟩
    refine ⟨hb,?_⟩
    rintro ⟨x,hx,he⟩
    have hy := he.2 _ hi hl
    rcases hx with rfl|⟨j,hj,rfl,hu⟩
    · exact not_le.mpr hM' hy
    exact not_le.mpr (hc j hj hy) hu
  rintro ⟨hb,hn⟩
  obtain ⟨x,hx,hm⟩ := Set.exists_min_image _ id (safe_finite S d u M b) ⟨M,hmem⟩
  have he : x ≤ M := hm _ hmem
  by_contra h
  apply hn
  refine ⟨x,hx,he.trans (le_mul_of_one_le_left hM.le hr),?_⟩
  intro i hi hl
  by_contra! ht
  apply h
  refine ⟨i,hi,hb,hl,ht.trans_le he,?_⟩
  intro j hj hd
  exact lt_of_not_ge (fun hu => not_le.mpr ht
    (le_trans (hm _ (Or.inr ⟨j,hj,rfl,hu⟩)) hd))

end Route.Design
