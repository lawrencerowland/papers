import Triples

/-! Prefixes here are the most recent sites. Any positive block can
be shortened at either end. Freshness also gives a positive extension. -/
namespace Eighteen
open Classical
noncomputable section

variable {p : Mass} {w v : Word} {f : Toss → Bool} {a : Toss}
    {l k : ℕ} {out inp : Bool → ℝ}

theorem Law.shorter (h : Law out inp p) (r : 0 < p (w++[a])) : 0 < p w := by
  obtain ⟨x,z⟩ := a
  have u := h.forget w
  have a := h.nonneg (w ++ [(false,false)])
  have b := h.nonneg (w ++ [(false,true)])
  have c := h.nonneg (w ++ [(true,false)])
  have d := h.nonneg (w ++ [(true,true)])
  cases x <;> cases z <;> linarith

theorem Law.recent (h : Law out inp p) (r : 0 < p (w++v)) : 0 < p w := by
  induction v generalizing w with
  | nil => simpa using r
  | cons a v ih =>
    apply h.shorter (a:=a)
    apply ih
    simpa using r

theorem Law.monotone (h : Law out inp p) (b : Bound p f l) (z : l ≤ k) : Bound p f k := by
  intro w u r
  have e : 0 < p (w.take l ++ w.drop l) := by simpa using r
  have t := b _ (by simp [List.length_take,u,z]) (h.recent e)
  simpa using t.append (w.drop l)

theorem Law.extend (h : Law out quarter p) (r : 0 < p w) : ∃ a, 0 < p (a::w) := by
  have y := h.fresh w true
  norm_num [quarter,weight] at y
  by_cases t : 0 < p ((false,true)::w)
  · exact ⟨_,t⟩
  · exact ⟨(true,true),by linarith⟩

theorem Law.drop (h : Law out quarter p) (r : 0 < p (a::w)) : 0 < p w := by
  obtain ⟨x,z⟩ := a
  have k := h.fresh w z
  have u := h.nonneg ((false,z)::w)
  have v := h.nonneg ((true,z)::w)
  cases z <;> cases x <;> norm_num [quarter,weight] at k <;> linarith

theorem current_age (h : Law out quarter p) (b : Bound p hit 17) (l : 17 ≤ w.length)
    (r : 0 < p w) : (run relaxed reset w).age < 15 := by
  have x : 0 < p (w.take 17 ++ w.drop 17) := by simpa using r
  have y : (w.take 17).length = 17 := by simp [List.length_take,l]
  have z := (b _ y (h.recent x)).weaken (g:=relaxed) (by
    rintro ⟨a,c⟩;cases a <;> cases c <;> decide)
  have k := (clock_test (run_tail (s:=reset) (by decide) relaxed (w.drop 17))
    relaxed (w.take 17)).mp z
  rw [← run_append,List.take_append_drop,y] at k
  omega

end
end Eighteen
