import Certificate.Protocol

noncomputable section
namespace Route.Adversary

def edge (A : ℝ) : Pair := (A,412+A)
def target (A t : ℝ) : Pair := (1.1*A,412-1.1*t)
def finish (F : Menu) (A t : ℝ) : Menu := insert (edge A) (insert (target A t) F)
def tolerance (n : ℕ) : ℝ := 1.1 + 0.08/9^n

/-- The reference level is attained both in the lower bound and by a
possibly affordable route. An ordinary price can retrieve a 10% witness. -/
def Instance (n : ℕ) (A : ℝ) (G : Menu) :=
  G.Finite ∧ G.ncard ≤ n+3 ∧ (∀ x ∈ G, Normal x) ∧
  (7,405) ∈ G ∧ edge A ∈ G ∧ Floor G 412 1 1 A ∧
  ∃ y, Guarded G 412 1 1 1.1 y ∧ Wins G (hinge 1 (412-1.1*A)) y

variable {P : Plan} {F G : Menu} {n : ℕ} {A B t : ℝ} {x : Pair}

theorem extras (h₁ : A ≤ t) (h₂ : t ≤ B) (ht : t = A ∨ t = B) :
    edge A ∈ Zone 0 A B ∧ target A t ∈ Zone 0 A B := by
  classical
  have a : A ∈ levels 0 A B := Finset.mem_filter.mpr ⟨by simp [mesh],le_rfl,h₁.trans h₂⟩
  have v : t ∈ levels 0 A B :=
    Finset.mem_filter.mpr ⟨by rcases ht with rfl|rfl <;> simp [mesh],h₁,h₂⟩
  exact ⟨Or.inl ⟨le_rfl,h₁.trans h₂,A,a,rfl⟩,
    Or.inr ⟨le_rfl,by simp only [target];linarith,t,v,rfl⟩⟩

theorem Stable.final_log (h : Stable P F n 0 A B) (h₁ : A ≤ t) (h₂ : t ≤ B) (ht : t = A ∨ t = B) :
    log P (finish F A t) n = log P F n ∧ ∀ S ∈ log P (finish F A t) n, S ⊆ F := by
  apply h
  · exact fun _ h => Or.inr (Or.inr h)
  rintro y (rfl|rfl|hy)
  · exact Or.inr (extras h₁ h₂ ht).1
  · exact Or.inr (extras h₁ h₂ ht).2
  exact Or.inl hy

theorem Prepared.floor (hf : Prepared F n B) (ha : 5 ≤ A) (hab : A ≤ B) (t : ℝ) :
    Floor (finish F A t) 412 1 1 A := by
  have h₀ : optimistic 412 1 1 (edge A) = A :=
    possible_eq zero_le_one zero_le_one (by simp [Possible,edge])
  refine ⟨edge A,Or.inl rfl,h₀,?_⟩
  rintro y (rfl|rfl|hy)
  · exact h₀.ge
  · refine le_trans ?_ (le_max_left _ _)
    simp only [target]
    linarith
  exact hab.trans (hf.2.2.2 _ hy).2.1

theorem Prepared.instance (hf : Prepared F n B) (ha : 5 ≤ A) (hab : A ≤ B)
    (hb : B ≤ 5.4) (h₁ : A ≤ t) (h₂ : t ≤ B) (ht : t = A ∨ t = B) : Instance n A (finish F A t) := by
  have hflo := hf.floor ha hab t
  have hsafe : Safe 412 1 (target A t) := by simp only [Safe,target]; linarith
  refine ⟨(hf.1.insert _).insert _,?_,?_,Or.inr (Or.inr hf.2.2.1),Or.inl rfl,hflo,
    target A t,⟨Or.inr (Or.inl rfl),hsafe,
      (secure_iff zero_le_one zero_le_one (by norm_num) hflo).mpr le_rfl⟩,
    Or.inr (Or.inl rfl),?_⟩
  · apply (Set.ncard_insert_le _ _).trans
    apply Nat.add_le_add_right _ 1
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hf.2.1 1)
  · rintro y (rfl|rfl|hy)
    · exact normal ha hb (extras h₁ h₂ ht).1
    · exact normal ha hb (extras h₁ h₂ ht).2
    exact (hf.2.2.2 _ hy).1
  intro y hy
  rw [hinge_max zero_le_one,hinge_max zero_le_one]
  have ht : (target A t).1+1*((target A t).2-(412-1.1*A)) ≤ (target A t).1 := by
    simp only [target];linarith
  rw [max_eq_left ht]
  rcases hy with rfl|rfl|hy
  · refine le_trans ?_ (le_max_right _ _)
    simp only [target,edge]
    linarith
  · exact le_max_left _ _
  by_cases he : Safe 412 1 y
  · refine le_trans ?_ (le_max_left _ _)
    simp only [target]
    linarith [(hf.2.2.2 y hy).2.2 he]
  refine le_trans ?_ (le_max_right _ _)
  simp only [Safe,target] at *
  linarith

theorem room (hb : B ≤ 5.4) (hw : B-A = 0.4/9^n) :
    tolerance n * A ≤ 1.1*B := by
  have he : 0 < (9:ℝ)^n := by positivity
  have hu := (eq_div_iff he.ne').mp hw
  unfold tolerance
  rw [add_mul,div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ he]
  have ha := sub_pos.mp (hw.symm ▸ div_pos (by norm_num : (0:ℝ) < 0.4) he :
    0 < B-A)
  linarith

theorem Prepared.forced (hf : Prepared F n B) (ha : 5 ≤ A) (hb : B ≤ 5.4)
    (hw : B-A = 0.4/9^n) (hr : Robust (finish F A t) 412 1 (tolerance n) x) :
    x = target A t := by
  have he := hr.2.2 (edge A) (Or.inl rfl) (by simp [Possible,edge])
  have hs := hr.2.1
  rcases hr.1 with hx|hx|hx
  · rw [hx] at hs
    simp only [Safe,edge] at hs
    linarith
  · exact hx
  exact (not_lt.mpr (he.trans (room hb hw)) ((hf.2.2.2 x hx).2.2 hs)).elim

theorem indistinguishable (P : Plan) (n : ℕ) :
    ∃ A F G, 5 ≤ A ∧ A ≤ 5.4 ∧ Instance n A F ∧ Instance n A G ∧
    log P F n = log P G n ∧
    ¬ ∃ x, Robust F 412 1 (tolerance n) x ∧ Robust G 412 1 (tolerance n) x := by
  obtain ⟨M,A,B,ha,hab,hb,hw,hf,h⟩ := survive P n 0
  refine ⟨A,finish M A A,finish M A B,ha,hab.le.trans hb,
    hf.instance ha hab.le hb le_rfl hab.le (Or.inl rfl),hf.instance ha hab.le hb hab.le le_rfl (Or.inr rfl),
    (h.final_log le_rfl hab.le (Or.inl rfl)).1.trans (h.final_log hab.le le_rfl (Or.inr rfl)).1.symm,?_⟩
  rintro ⟨x,hx,hy⟩
  have he := congrArg Prod.snd ((hf.forced ha hb hw hx).symm.trans (hf.forced ha hb hw hy))
  simp only [target] at he
  linarith

theorem no_finite_strategy (P : Plan) (n : ℕ) (select : List Menu → Pair) :
    ∃ A F, 5 ≤ A ∧ A ≤ 5.4 ∧ Instance n A F ∧
      ¬ Robust F 412 1 (tolerance n) (select (log P F n)) := by
  obtain ⟨A,F,G,ha,hb,hf,hg,he,h⟩ := indistinguishable P n
  by_cases hx : Robust F 412 1 (tolerance n) (select (log P F n))
  · exact ⟨A,G,ha,hb,hg,by rw [← he]; exact fun hy => h ⟨_,hx,hy⟩⟩
  exact ⟨A,F,ha,hb,hf,hx⟩

/-- A second pair of indistinguishable menus even separates all robust
distances. It need not share the same reference level. -/
theorem separate_distances (P : Plan) (n : ℕ) :
    ∃ A B F G, 5 ≤ A ∧ A < B ∧ B ≤ 5.4 ∧ B-A = 0.4/9^n ∧
      Instance n A F ∧ Instance n B G ∧ log P F n = log P G n ∧
      (∀ x, Robust F 412 1 (tolerance n) x → x.1 = 1.1*A) ∧
      (∀ y ∈ G, Safe 412 1 y → 1.1*B ≤ y.1) := by
  obtain ⟨M,A,B,ha,hab,hb,hw,hf,h⟩ := survive P n 0
  have hd : Stable P M n 0 B B := by
    refine fun G hi ho => h G hi (ho.trans ?_)
    apply Set.union_subset_union_right
    classical
    have ht : B ∈ levels 0 A B := Finset.mem_filter.mpr ⟨by simp [mesh],hab.le,le_rfl⟩
    rintro x (⟨i,j,t,hu,e⟩|⟨i,j,t,hu,e⟩)
    · have hh := le_antisymm (between hu).1 (between hu).2
      exact Or.inl ⟨hab.le.trans i,j,B,ht,hh.symm ▸ e⟩
    have hh := le_antisymm (between hu).1 (between hu).2
    exact Or.inr ⟨by linarith,j,B,ht,hh.symm ▸ e⟩
  refine ⟨A,B,finish M A A,finish M B B,ha,hab,hb,hw,
    hf.instance ha hab.le hb le_rfl hab.le (Or.inl rfl),hf.instance (ha.trans hab.le) le_rfl hb le_rfl le_rfl (Or.inl rfl),
    (h.final_log le_rfl hab.le (Or.inl rfl)).1.trans (hd.final_log le_rfl le_rfl (Or.inl rfl)).1.symm,?_,?_⟩
  · intro x hx
    rw [hf.forced ha hb hw hx]; rfl
  rintro y (rfl|rfl|hy) hs
  · simp only [Safe,edge] at hs
    linarith
  · exact le_rfl
  exact ((hf.2.2.2 _ hy).2.2 hs).le

end Route.Adversary
