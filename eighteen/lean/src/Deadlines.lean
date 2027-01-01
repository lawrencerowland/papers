import WindowsCoin

/-! A valid law cannot visit a state that is too late to be
rescued by its next two sites. Conversely a machine that rounds
each update to a worse live state still reports genuine triples. -/
namespace Eighteen
open Classical
noncomputable section

variable {s t u : Clock} {w : Word} {p : Mass} {g : ℕ}

theorem plausible.tail (h : plausible s) : s.tail ≤ 2 := by
  rcases h with rfl|r
  · decide
  · exact r.2

theorem plausible.next (h : plausible s) (b : Bool) : plausible (advance s b) := by
  rcases h with rfl|⟨l,i⟩
  · cases b <;> simp [plausible,advance,reset]
  cases b <;> by_cases k : s.tail = 2 <;> simp [plausible,advance,k,reset]
  omega

theorem sound_clock (f : Toss → Bool) (w : Word) : plausible (run f reset w) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons _ _ ih => exact ih.next _

theorem possible_age (h : plausible s) (a b : Bool)
    (u : s.age < g) (v : (advance s a).age < g)
    (k : (advance (advance s a) b).age < g) : live g s := by
  refine ⟨h,?_⟩
  have d := h.tail
  by_cases p : s.tail = 2
  · omega
  have q : s.tail = 0 ∨ s.tail = 1 := by omega
  rcases q with q|q <;> cases a <;> cases b <;>
    simp [advance,q,reset] at v k ⊢ <;> omega

theorem needed (h : Law quarter quarter p) (b : Bound p hit 17)
    (l : 17 ≤ w.length) (r : 0 < p w) : live 15 (run relaxed reset w) := by
  obtain ⟨i,a⟩ := h.extend r
  obtain ⟨j,c⟩ := h.extend a
  exact possible_age (sound_clock _ _) (relaxed i) (relaxed j) (current_age h b l r)
    (current_age h b (by simp;omega) a) (current_age h b (by simp;omega) c)

theorem worse.trans (h : worse s t) (e : worse t u) : worse s u :=
  ⟨h.1.trans e.1,e.2.trans h.2⟩

theorem worse.step (h : worse s t) (r : s.tail ≤ 2) (b : Bool) :
    worse (advance s b) (advance t b) := by
  obtain ⟨p,q⟩ := h
  cases b <;> by_cases x : s.tail = 2 <;> by_cases y : t.tail = 2 <;>
    simp [worse,advance,x,y,reset] <;> omega

theorem enough (l : w.length = 18) (h : worse (run hit reset w) s)
    (v : live 16 s) : Three hit w := by
  apply (clock_test (s:=reset) (by decide) hit w).mpr
  have r := v.1.tail
  have e := v.2
  have c := h.1
  omega

end
end Eighteen
