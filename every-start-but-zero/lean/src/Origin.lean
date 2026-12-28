import Copying
open Set Function
namespace DayZero
variable {n m k l b t i j r s u v p q a d h z : ℕ}

open Mark

/- At an aligned origin, an ordinary word and every variant
   with positive address have no mark. If there is a red mark,
   the remaining block therefore reads the exchanged word. -/
theorem leading {y : Row} (e : plainBlock n y) (k : y 0 = red)
    (p : 0 < u) (d : u < width n) : y u = flip (W n u) := by
  obtain ⟨b,f|⟨a,l,f⟩⟩ := e
  · rw [f 0 (pos _),start] at k
    cases b <;> cases k
  rw [f 0 (pos _)] at k
  rcases Nat.eq_zero_or_pos a with g|g
  · subst a
    rw [origin (pos _),if_pos rfl] at k
    cases b
    · rw [f u d,origin d,if_neg p.ne']
      rfl
    cases k
  rw [unchanged_start g l] at k
  cases b <;> cases k

def redDays := {t : ℕ | diary t = red}

theorem zero_blank : 0 ∉ redDays := by
  change diary 0 ≠ red
  rw [diary,start]
  decide

theorem first_clash (e : u ∈ redDays) (d : u < width n) (p : t * width n ∈ redDays) :
    t * width n + u ∉ redDays := by
  have h : 0 < u := Nat.pos_of_ne_zero (fun f => zero_blank (f ▸ e))
  have g : cut diary (t * width n) 0 = red := by rw [cut,Nat.add_zero];exact p
  have v := leading (aligned n t) g h d
  change cut diary (t * width n) u ≠ red
  rw [v,← diary_agrees d]
  exact no_fixed_red _ e

theorem clash (p : u ∈ redDays) :
    ∃ b : ℕ, 0 < b ∧ ∀ t, b ∣ t → t ∈ redDays → t+u ∉ redDays := by
  refine ⟨width u,pos _,?_⟩
  rintro _ ⟨k,rfl⟩
  rw [Nat.mul_comm]
  exact first_clash p (wid _)

theorem stretch (s : slot n = 0) (l : t < width n) (p : 0 < i) (q : i < 5) :
    diary (i * width n + t) = side (decide (3 ≤ i)) (V n 0 t) := by
  rw [diary_agrees (in_cell q l),at_slot p l,s]

theorem aperiodic (e : 0 < d) (k : ℕ) : ¬ ∀ t ≥ k, diary (t+d) = diary t := by
  intro q
  obtain ⟨n,u,f⟩ := often 0 (k+d)
  have c := wid n
  let t := width n - d
  have v : t < width n := by dsimp only [t];omega
  have r : t+d = width n := by dsimp only [t];omega
  have a := q (1 * width n + t) (by omega)
  have b := q (2 * width n + t) (by omega)
  rw [show 1 * width n + t+d = 2 * width n + 0 by omega,stretch f (pos _) (by decide) (by decide),
      stretch f v (by decide) (by decide),special (pos _)] at a
  rw [show 2 * width n + t+d = 3 * width n + 0 by omega,stretch f (pos _) (by decide) (by decide),
      stretch f v (by decide) (by decide),special (pos _)] at b
  exact (show red ≠ blue by decide) (a.trans b.symm)

end DayZero

#print axioms DayZero.leading
#print axioms DayZero.zero_blank
#print axioms DayZero.first_clash
#print axioms DayZero.clash
#print axioms DayZero.stretch
#print axioms DayZero.aperiodic
